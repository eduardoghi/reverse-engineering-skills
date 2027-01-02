//! The answers for the calls of small images, by the fields of an answer and
//! not by how the text or the JSON shows them.

use super::*;
use crate::cfg::search_work;
use crate::class_images::{Class, Interface, Package, Vmt, put32};
use crate::dataflow::DEFINITIONS;
use crate::dataflow::frame::{LocalSite, StoredFrom};
use crate::semantics::ops::EAX;
use crate::symbols::Relocations;
use crate::values::DefEvidence;
use crate::values::local::LocalQuery;

mod called;
mod changed;
mod contradictions;
mod created;
mod cut;
mod entered;
mod given;
mod interfaces;
mod left;
mod limits;
mod open;
mod places;
mod private;
mod reached;
mod received;
mod returned;
mod strays;
mod typed;
mod variables;
mod writes;

/// An answer.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Seen {
    level: &'static str,
    form: &'static str,
    /// Without `known-addresses`, which every answer with targets has ([`ask_within`]).
    assumed: Vec<&'static str>,
    missing: Vec<&'static str>,
    /// The names and the address of each contradiction.
    conflicts: Vec<(Vec<&'static str>, u64)>,
    reach: bool,
    function: Option<Va>,
    offset: i32,
    /// The code and the VMT of each row, with the image.
    rows: Vec<(usize, u64, u64)>,
}

type Answered = Result<Seen, String>;

struct Run {
    answers: Vec<Answered>,
    report: VcallReport,
}

fn ask(files: &[&[u8]], sites: &[u32], options: &VcallOptions) -> Run {
    ask_within(files, sites, options, &mut Budget::default())
}

fn ask_within(files: &[&[u8]], sites: &[u32], options: &VcallOptions, budget: &mut Budget) -> Run {
    let images: Vec<_> = files
        .iter()
        .map(|file| PeView::parse(file, budget).unwrap())
        .collect();
    let views: Vec<_> = images.iter().collect();
    let sites: Vec<_> = sites.iter().map(|&site| Va(u64::from(site))).collect();
    solve(&views, &sites, options, budget, |report, solved, places| {
        assert_noted(solved);
        let see = |&at: &usize| {
            let place = solved.place(at);
            let Place {
                traced, lists, at, ..
            } = place;
            let one = &traced.sites[at].1;
            let Ok(facts) = &one.facts else {
                return Err(traced.text(one.text).to_owned());
            };
            let answer = Answer::of(&place, facts);
            let rows = answer.lists.iter().flat_map(|list| lists.rows(list));
            let known = |name: &&str| *name == "known-addresses";
            let entered = answer.assumed.names().any(|name| known(&name));
            assert!(entered || !answer.level.has_targets());
            Ok(Seen {
                level: answer.level.as_str(),
                form: facts.form.as_str(),
                assumed: answer.assumed.names().filter(|name| !known(name)).collect(),
                missing: answer.lacks.names().collect(),
                conflicts: conflicts(&place),
                reach: !facts.reach.is_empty(),
                function: facts.function.map(|function| function.start),
                offset: facts.offset,
                rows: rows
                    .map(|row| (row.vmt.image, row.target.code.0, row.vmt.va.0))
                    .collect(),
            })
        };
        Ok(Run {
            answers: places.iter().map(see).collect(),
            report,
        })
    })
    .unwrap()
}

/// A trace has noted what its calls wait for, which is all that tells whether a
/// pass has any to ask.
fn assert_noted(solved: &Solved<'_, '_>) {
    let gained = solved.gained.iter().map(|gained| &gained.solved.traced);
    for traced in std::iter::once(&solved.traced).chain(gained) {
        let facts = traced.sites.iter().filter_map(|(_, one)| one.facts.ok());
        let open: Vec<_> = facts.filter_map(|facts| facts.open).collect();
        for last in LAST {
            let wanted = Pass::Last(last, None).is_wanted(traced);
            assert_eq!(wanted, open.contains(&last), "{last:?}");
        }
        let others = open.iter().any(|open| !LAST.contains(open));
        assert_eq!(Pass::Others.is_wanted(traced), others, "{open:?}");
    }
}

/// The names and the address of each contradiction of `place`.
fn conflicts(place: &Place<'_, '_, '_>) -> Vec<(Vec<&'static str>, u64)> {
    let certain = place.denials.certain();
    let each = certain.map(|one| {
        (
            super::denied::assumptions(one).names().collect(),
            one.at.va.0,
        )
    });
    each.collect()
}

fn one(files: &[&[u8]], site: u32, options: &VcallOptions) -> Seen {
    ask(files, &[site], options).answers.remove(0).unwrap()
}

/// Everything but `names`.
fn refusing(names: &[&str]) -> VcallOptions {
    let refused = names.iter().fold(Assumptions::NONE, |set, name| {
        set.union(Assumptions::named(name).unwrap())
    });
    VcallOptions {
        accepted: Assumptions::ALL.without(refused),
        ..VcallOptions::default()
    }
}

/// `TBase` with two methods and `TLeaf` below it, which has its own second
/// one, and functions after them.
struct App {
    package: Package,
    methods: [u32; 3],
    base: Vmt,
    leaf: Vmt,
}

/// A piece of a function.
#[derive(Clone, Copy)]
enum Code<'c> {
    Bytes(&'c [u8]),
    /// The opcode of an instruction and the address after it.
    Address(u8, u32),
    /// A call to an address.
    Call(u32),
    /// A jump to an address.
    Jump(u32),
    /// The call that is asked.
    Site(&'c [u8]),
}
use Code::{Address, Bytes, Call, Jump, Site};

/// `call [ebx+4]` and `call [edx+4]`.
const BY_EBX: Code<'static> = Site(&[0xff, 0x53, 4]);
const BY_EDX: Code<'static> = Site(&[0xff, 0x52, 4]);
/// `mov edx, [eax]`.
const TABLE: Code<'static> = Bytes(&[0x8b, 0x10]);
const RET: Code<'static> = Bytes(&[0xc3]);
/// `call [ecx]`, of which nothing is known.
const UNKNOWN_CALL: Code<'static> = Bytes(&[0xff, 0x11]);

/// Keeps what comes next from what the data before it may enter as code, by its end or by the bytes
/// of a short jump, which may go to one of the 64 bytes before a part.
fn apart(package: &mut Package) {
    package.put(&[0xcc; 224]);
}

/// Adds a function to `package` and returns its start and the last site.
fn put(package: &mut Package, pieces: &[Code<'_>]) -> (u32, u32) {
    package.align();
    let start = package.here();
    let mut site = start;
    for &piece in pieces {
        match piece {
            Bytes(bytes) => {
                package.put(bytes);
            }
            Address(opcode, va) => {
                package.put(&[opcode]);
                package.pointer(va);
            }
            Call(target) | Jump(target) => {
                let opcode = if matches!(piece, Call(_)) { 0xe8 } else { 0xe9 };
                package.put(&[opcode]);
                let after = package.here() + 4;
                package.dword(target.wrapping_sub(after));
            }
            Site(bytes) => site = package.put(bytes),
        }
    }
    (start, site)
}

/// Adds the cast of `as`, which asks a routine whether the object is one of the class and calls
/// another one for the error.
fn as_cast(package: &mut Package) -> u32 {
    let other = package.method();
    let code = [
        // push ebx; mov ebx, eax
        Bytes(&[0x53, 0x8b, 0xd8]),
        Call(other),
        // test al, al; jne over the error
        Bytes(&[0x84, 0xc0, 0x75, 5]),
        Call(other),
        // mov eax, ebx; pop ebx; ret
        Bytes(&[0x8b, 0xc3, 0x5b, 0xc3]),
    ];
    put(package, &code).0
}

impl App {
    fn new() -> Self {
        let mut package = Package::new("app.bpl");
        let methods = [(); 3].map(|()| package.method());
        let base = package.class(Class {
            name: b"TObject",
            methods: &methods[..2],
            ..Class::default()
        });
        let leaf = package.class(Class {
            name: b"TLeaf",
            parent: base.cell,
            methods: &[methods[0], methods[2]],
            ..Class::default()
        });
        package.class(Class {
            name: b"TObject",
            ..Class::default()
        });
        apart(&mut package);
        Self {
            package,
            methods,
            base,
            leaf,
        }
    }

    /// Adds an exported function and returns its start and the last site.
    fn function(&mut self, pieces: &[Code<'_>]) -> (u32, u32) {
        let (start, site) = put(&mut self.package, pieces);
        self.package.export(&format!("@App@F{start:x}$qqrv"), start);
        (start, site)
    }

    fn row(&self, method: usize, class: Vmt) -> (usize, u64, u64) {
        (0, self.methods[method].into(), class.vmt.into())
    }
}

/// The table of a call that reads the second slot of any class.
fn both(app: &App) -> Vec<(usize, u64, u64)> {
    vec![app.row(1, app.base), app.row(2, app.leaf)]
}

#[test]
fn the_form_of_a_call_says_what_its_answer_is() {
    let mut app = App::new();
    let (base, leaf) = (app.base.vmt, app.leaf.vmt);
    let any = both(&app);
    let of_base = vec![app.row(1, app.base)];
    let of_leaf = vec![app.row(2, app.leaf)];
    let none = Vec::new();
    let cases: Vec<(&str, Vec<Code<'_>>, _, _, Vec<&str>, Vec<_>)> = vec![
        (
            "the VMT of a class",
            vec![Address(0xba, leaf), BY_EDX, RET],
            "class-table",
            "conditional",
            vec![],
            of_leaf.clone(),
        ),
        (
            "one VMT or the other",
            // test eax, eax; mov edx, base; je over the next one
            vec![
                Bytes(&[0x85, 0xc0]),
                Address(0xba, base),
                Bytes(&[0x74, 5]),
                Address(0xba, leaf),
                BY_EDX,
                RET,
            ],
            "class-table",
            "conditional",
            vec![],
            [of_base.clone(), of_leaf.clone()].concat(),
        ),
        (
            "two VMTs, one of them by two paths",
            // test eax, eax; mov edx, leaf; je over the others; mov edx, base;
            // je over the next one
            vec![
                Bytes(&[0x85, 0xc0]),
                Address(0xba, leaf),
                Bytes(&[0x74, 12]),
                Address(0xba, base),
                Bytes(&[0x74, 5]),
                Address(0xba, leaf),
                BY_EDX,
                RET,
            ],
            "class-table",
            "conditional",
            vec![],
            [of_base, of_leaf.clone()].concat(),
        ),
        (
            "one VMT by two paths",
            // test eax, eax; mov edx, leaf; je over the next one
            vec![
                Bytes(&[0x85, 0xc0]),
                Address(0xba, leaf),
                Bytes(&[0x74, 5]),
                Address(0xba, leaf),
                BY_EDX,
                RET,
            ],
            "class-table",
            "conditional",
            vec![],
            of_leaf.clone(),
        ),
        (
            "a VMT from another register",
            // mov ecx, leaf; mov edx, ecx
            vec![Address(0xb9, leaf), Bytes(&[0x8b, 0xd1]), BY_EDX, RET],
            "class-table",
            "conditional",
            vec![],
            of_leaf.clone(),
        ),
        (
            "a VMT in eax",
            vec![Address(0xb8, leaf), Site(&[0xff, 0x50, 4]), RET],
            "class-table",
            "conditional",
            vec![],
            of_leaf.clone(),
        ),
        (
            "a VMT or an argument",
            // test eax, eax; je over the next one
            vec![
                Bytes(&[0x85, 0xc0, 0x74, 5]),
                Address(0xba, leaf),
                BY_EDX,
                RET,
            ],
            "pointer",
            "unknown",
            vec!["pointer-value"],
            none.clone(),
        ),
        (
            "an address that is no VMT",
            vec![Address(0xba, leaf + 4), BY_EDX, RET],
            "pointer",
            "unknown",
            vec!["pointer-value"],
            none.clone(),
        ),
        (
            "a VMT without the slot",
            vec![Address(0xba, leaf), Site(&[0xff, 0x52, 0x40]), RET],
            "class-table",
            "unknown",
            vec!["slot"],
            none.clone(),
        ),
        (
            "the table of an object",
            vec![TABLE, BY_EDX, RET],
            "object",
            "candidate",
            vec!["object-type"],
            any.clone(),
        ),
        (
            "the table of an object, moved by xchg",
            // mov ecx, [eax]; xchg ecx, edx
            vec![Bytes(&[0x8b, 0x08, 0x87, 0xca]), BY_EDX, RET],
            "object",
            "candidate",
            vec!["object-type"],
            any.clone(),
        ),
        (
            "the table of an object, by the stack",
            // push [eax]; pop edx
            vec![Bytes(&[0xff, 0x30, 0x5a]), BY_EDX, RET],
            "pointer",
            "unknown",
            vec!["pointer-value"],
            none.clone(),
        ),
        (
            "the tables of two objects",
            // mov edx, [eax]; test eax, eax; je over mov edx, [ecx]
            vec![
                TABLE,
                Bytes(&[0x85, 0xc0, 0x74, 2, 0x8b, 0x11]),
                BY_EDX,
                RET,
            ],
            "object",
            "candidate",
            vec!["object-type"],
            any.clone(),
        ),
        (
            "an object or what edx had",
            // test eax, eax; je over mov edx, [eax]
            vec![Bytes(&[0x85, 0xc0, 0x74, 2]), TABLE, BY_EDX, RET],
            "mixed",
            "unknown",
            vec!["base-definition"],
            none.clone(),
        ),
        (
            "a class reference",
            vec![Site(&[0xff, 0x50, 4]), RET],
            "class-reference",
            "candidate",
            vec!["class-value"],
            any.clone(),
        ),
        (
            "a class reference in another register",
            // mov edx, eax
            vec![Bytes(&[0x8b, 0xd0]), BY_EDX, RET],
            "class-reference",
            "candidate",
            vec!["class-value"],
            any.clone(),
        ),
        (
            "an event",
            // mov edx, eax; mov eax, [edx+8]
            vec![Bytes(&[0x8b, 0xd0, 0x8b, 0x42, 8]), BY_EDX, RET],
            "method-pointer",
            "unknown",
            vec!["pointer-value"],
            none.clone(),
        ),
        (
            "the dword of another object",
            // mov edx, eax; mov eax, [ecx+8]
            vec![Bytes(&[0x8b, 0xd0, 0x8b, 0x41, 8]), BY_EDX, RET],
            "pointer",
            "unknown",
            vec!["pointer-value"],
            none.clone(),
        ),
        (
            "a dword after the next one",
            // mov edx, eax; mov eax, [edx+12]
            vec![Bytes(&[0x8b, 0xd0, 0x8b, 0x42, 12]), BY_EDX, RET],
            "pointer",
            "unknown",
            vec!["pointer-value"],
            none.clone(),
        ),
        (
            "the dword of one of two pointers",
            // mov edx, eax; test ecx, ecx; je over mov edx, ecx; mov eax, [edx+8]
            vec![
                Bytes(&[0x8b, 0xd0, 0x85, 0xc9, 0x74, 2, 0x8b, 0xd1]),
                Bytes(&[0x8b, 0x42, 8]),
                BY_EDX,
                RET,
            ],
            "pointer",
            "unknown",
            vec!["pointer-value"],
            none.clone(),
        ),
        (
            "a VMT kept at the top of the stack",
            // push leaf; mov edx, [esp]; pop ecx
            vec![
                Address(0x68, leaf),
                Bytes(&[0x8b, 0x14, 0x24, 0x59]),
                BY_EDX,
                RET,
            ],
            "pointer",
            "unknown",
            vec!["pointer-value"],
            none.clone(),
        ),
        (
            "a VMT kept below the top of the stack",
            // push leaf; push eax; mov edx, [esp+4]; pop ecx; pop ecx
            vec![
                Address(0x68, leaf),
                Bytes(&[0x50, 0x8b, 0x54, 0x24, 4, 0x59, 0x59]),
                BY_EDX,
                RET,
            ],
            "pointer",
            "unknown",
            vec!["pointer-value"],
            none.clone(),
        ),
        (
            "a field of an object",
            // mov edx, [eax+4]
            vec![Bytes(&[0x8b, 0x50, 4]), BY_EDX, RET],
            "pointer",
            "unknown",
            vec!["pointer-value"],
            none.clone(),
        ),
        (
            "one of two class references",
            // test ecx, ecx; je over mov eax, ecx
            vec![
                Bytes(&[0x85, 0xc9, 0x74, 2, 0x8b, 0xc1]),
                Site(&[0xff, 0x50, 4]),
                RET,
            ],
            "class-reference",
            "candidate",
            vec!["class-value"],
            any.clone(),
        ),
        (
            "a pointer that comes in ecx",
            vec![Site(&[0xff, 0x51, 4]), RET],
            "pointer",
            "unknown",
            vec!["pointer-value"],
            none,
        ),
    ];
    let sites: Vec<_> = cases
        .iter()
        .map(|(_, code, ..)| app.function(code))
        .collect();
    let file = app.package.build();
    for ((what, _, form, level, missing, rows), (start, site)) in cases.into_iter().zip(sites) {
        let seen = one(&[&file], site, &VcallOptions::default());
        let offset = if missing == ["slot"] { 0x40 } else { 4 };
        assert_eq!(
            seen,
            Seen {
                level,
                form,
                assumed: vec![],
                missing,
                conflicts: Vec::new(),
                reach: false,
                function: Some(Va(start.into())),
                offset,
                rows,
            },
            "{what}"
        );
    }
}

/// A site that is no call through a register stops only its own answer.
#[test]
fn a_site_without_a_call_has_an_error_and_the_others_their_answers() {
    let mut app = App::new();
    let (start, site) = app.function(&[Address(0xba, app.leaf.vmt), BY_EDX, RET]);
    // The byte after an opcode of two bytes reads as a call too.
    let (_, long) = app.function(&[Site(&[0x81, 0xc1, 0xff, 0x52, 4, 0]), RET]);
    let file = app.package.build();
    let sites = [start, long + 2, site, 0x10, app.leaf.vmt];
    let answers = ask(&[&file], &sites, &VcallOptions::default()).answers;
    let errors = [
        "not an indirect call through a register: mov edx, ",
        "no instruction starts here, it lies inside the instruction at ",
        "",
        "not in the code of the file",
        "not in the code of the file",
    ];
    for (answer, error) in answers.iter().zip(errors) {
        match answer {
            Ok(seen) => assert_eq!((seen.level, error), ("conditional", "")),
            Err(text) => assert!(!error.is_empty() && text.starts_with(error), "{text}"),
        }
    }
}

/// A jump planted elsewhere names constants that read as a prologue and the
/// opcode of `mov eax, imm32`, whose flow holds the call inside that
/// instruction. The site answers as without the jump.
#[test]
fn a_false_start_that_engulfs_a_call_denies_no_instruction() {
    let answer = |planted: bool| {
        let mut app = App::new();
        let package = &mut app.package;
        package.align();
        package.put(b"\x0bABCDEFGHIJK");
        // push ebp; mov ebp, esp; mov eax, imm32
        let false_start = package.put(&[0x55, 0x8b, 0xec, 0xb8]);
        // call [edx+4]; ret
        let site = package.put(&[0xff, 0x52, 4]);
        package.put(&[0xc3, 0x5d, 0xc3]);
        package.align();
        // A `jmp` when planted, and else a `test` of the same length.
        let after = package.put(&[if planted { 0xe9 } else { 0xa9 }]) + 5;
        package.put(&false_start.wrapping_sub(after).to_le_bytes());
        let file = app.package.build();
        ask(&[&file], &[site], &VcallOptions::default())
            .answers
            .remove(0)
    };
    let plain = answer(false);
    assert!(
        matches!(&plain, Err(text) if text.starts_with("no owner was found")),
        "{plain:?}"
    );
    assert_eq!(answer(true), plain);
}

/// What an answer supposes is listed, and refusing it takes the answer away
/// and names it as missing.
#[test]
fn a_refused_assumption_lowers_the_answer_that_rests_on_it() {
    let mut app = App::new();
    let leaf = app.leaf.vmt;
    // push ebp; mov ebp, esp; call [ecx]; mov esp, ebp; pop ebp
    let body = [0x55, 0x8b, 0xec, 0xff, 0x11, 0x8b, 0xe5, 0x5d];
    let (saves, _) = app.function(&[Bytes(&body), RET]);
    let (push, pop) = (Bytes(&[0x53]), Bytes(&[0x5b]));
    let guarded = |call| [push, Address(0xbb, leaf), call, BY_EBX, pop, RET];
    let (_, by_convention) = app.function(&guarded(UNKNOWN_CALL));
    let (_, by_body) = app.function(&guarded(Call(saves)));
    let file = app.package.build();
    let level = |site, options: &VcallOptions| one(&[&file], site, options);
    for (site, name) in [
        (by_convention, "abi-assumed"),
        (by_body, "abi-body-under-abi"),
    ] {
        let all = level(site, &VcallOptions::default());
        assert!(all.reach);
        assert_eq!(all.assumed, [name]);
        assert_eq!(all.missing, [""; 0]);
        assert_eq!(all.form, "class-table");
        let refused = level(site, &refusing(&[name]));
        assert_eq!((refused.level, refused.form), ("unknown", "unknown"));
        assert_eq!(refused.missing, [name]);
        assert!(refused.assumed.is_empty() && refused.rows.is_empty());
        let reach = level(site, &refusing(&["returns"]));
        assert_eq!((reach.level, reach.missing), ("unknown", vec!["returns"]));
        let others: Vec<_> = Assumptions::ALL
            .names()
            .filter(|other| ![name, "returns", "known-addresses"].contains(other))
            .collect();
        assert_eq!(level(site, &refusing(&others)), all);
    }
    // mov ebx, [eax], a load that the call may not have kept.
    let load = Bytes(&[0x8b, 0x18]);
    let mut app = App::new();
    let (_, object) = app.function(&[push, load, UNKNOWN_CALL, BY_EBX, pop, RET]);
    let (_, plain) = app.function(&[Address(0xba, app.leaf.vmt), BY_EDX, RET]);
    let file = app.package.build();
    let level = |site, options: &VcallOptions| one(&[&file], site, options);
    let all = level(object, &VcallOptions::default());
    assert_eq!((all.level, all.form), ("candidate", "object"));
    assert_eq!(all.assumed, ["abi-assumed"]);
    let refused = level(object, &refusing(&["abi-assumed"]));
    assert_eq!((refused.level, refused.form), ("unknown", "unknown"));
    assert_eq!(refused.missing, ["abi-assumed"]);

    let names = Assumptions::ALL.names();
    let names: Vec<_> = names.filter(|&name| name != "known-addresses").collect();
    let all = level(plain, &VcallOptions::default());
    assert_eq!(all.level, "conditional");
    assert_eq!(level(plain, &refusing(&names)), all);
}

/// Six functions, two of them with two calls.
fn many() -> (Vec<u8>, Vec<u32>) {
    let mut app = App::new();
    let leaf = app.leaf.vmt;
    let mut sites = Vec::new();
    for at in 0..3 {
        sites.push(app.function(&[TABLE, BY_EDX, RET]).1);
        let (_, last) = app.function(&[
            Bytes(&[0x53]),
            Address(0xbb, leaf),
            Bytes(&[0xff, 0x53, 0]),
            BY_EBX,
            Bytes(&[0x5b]),
            RET,
        ]);
        sites.extend([last - 3, last]);
        if at == 1 {
            sites.push(last + 1);
        }
    }
    (app.package.build(), sites)
}

#[test]
fn an_answer_depends_on_no_other_site_and_on_no_lot() {
    let (file, sites) = many();
    let alone: Vec<_> = sites
        .iter()
        .map(|&site| ask(&[&file], &[site], &VcallOptions::default()).answers)
        .collect();
    let alone = alone.concat();
    let backwards: Vec<_> = (0..sites.len()).rev().collect();
    let repeated: Vec<_> = (0..sites.len()).flat_map(|at| [at, 0, at]).collect();
    for lot in [1, 2, 8, 64] {
        let options = VcallOptions {
            lot,
            ..VcallOptions::default()
        };
        for order in [&backwards, &repeated] {
            let asked: Vec<_> = order.iter().map(|&at| sites[at]).collect();
            let run = ask(&[&file], &asked, &options);
            let expected: Vec<_> = order.iter().map(|&at| alone[at].clone()).collect();
            assert_eq!(run.answers, expected);
            assert_eq!(run.report.distinct, sites.len() as u64);
            assert_eq!(run.report.functions, 6, "each function is asked once");
        }
    }
}

/// Whatever the quota, an answer is the whole one or says that it is not.
#[test]
fn a_quota_leaves_sites_incomplete_and_never_with_less() {
    let _rest = crate::vcall::entered::Skipped::new();
    let (file, sites) = many();
    let whole = ask(&[&file], &sites, &VcallOptions::default()).answers;
    let mut counts = std::collections::BTreeSet::new();
    for step in 0..400 {
        let options = VcallOptions {
            session_limits: Some(CfgLimits {
                session_work: step * 50,
                ..CfgLimits::default()
            }),
            ..VcallOptions::default()
        };
        let run = ask(&[&file], &sites, &options);
        let mut left = 0;
        for (answer, whole) in run.answers.iter().zip(&whole) {
            match answer {
                Ok(seen) if seen.level == "incomplete" => {
                    left += 1;
                    assert_eq!(seen.missing, ["budget"]);
                    assert!(seen.rows.is_empty() && seen.assumed.is_empty());
                }
                _ => assert_eq!(answer, whole),
            }
        }
        assert_eq!(run.report.incomplete.sites, left);
        assert_eq!(run.report.incomplete.lowest.is_some(), left > 0);
        counts.insert(left);
    }
    assert!(counts.contains(&0) && counts.len() > 3, "{counts:?}");
}

/// The text or the JSON of the answers for `sites`.
fn written(file: &[u8], sites: &[u32], json: bool) -> String {
    written_within(file, sites, json, &mut Budget::default())
}

fn written_within(file: &[u8], sites: &[u32], json: bool, budget: &mut Budget) -> String {
    let image = PeView::parse(file, budget).unwrap();
    let sites: Vec<_> = sites.iter().map(|&site| Va(u64::from(site))).collect();
    let options = VcallOptions {
        json,
        ..VcallOptions::default()
    };
    let mut out = Vec::new();
    run_vcall(&mut out, &[&image], &sites, &options, budget).unwrap();
    String::from_utf8(out).unwrap()
}

/// A function with a call through the VMT of a class, and before it and
/// `between` others, one that sets another table and jumps to that call.
struct Entered {
    file: Vec<u8>,
    other: u32,
    start: u32,
    site: u32,
}

fn entered(between: usize) -> Entered {
    // The first layout only gives the address of the call.
    let layout = |to: u32| {
        let mut app = App::new();
        app.package.align();
        let after = app.package.here() + 10;
        let [a, b, c, d] = to.wrapping_sub(after).to_le_bytes();
        let jump = Bytes(&[0xe9, a, b, c, d]);
        let (other, _) = app.function(&[Address(0xba, app.base.vmt), jump]);
        for _ in 0..between {
            app.function(&[RET]);
        }
        let (start, site) = app.function(&[Address(0xba, app.leaf.vmt), BY_EDX, RET]);
        Entered {
            file: app.package.build(),
            other,
            start,
            site,
        }
    };
    layout(layout(0).site)
}

/// The table of a function that jumps to the call of another one is not that
/// of the other one, so neither answers when both are known to have it.
#[test]
fn a_call_that_two_functions_reach_has_no_owner() {
    let Entered {
        file,
        other,
        start,
        site,
    } = entered(0);
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("unknown", "unknown"));
    assert_eq!(
        (seen.missing, seen.function),
        (vec!["base-definition"], None)
    );
    assert!(seen.rows.is_empty());
    let text = written(&file, &[site], false);
    let owners = [start, other].map(|start| format!("0x{start:08x}"));
    let either = [
        format!("owners disagree ({} or {})", owners[0], owners[1]),
        format!("owners disagree ({} or {})", owners[1], owners[0]),
    ];
    assert!(either.iter().any(|line| text.contains(line)), "{text}");
    assert!(written(&file, &[site], true).contains("\"function\": null"));
}

/// The same with the other function out of the search. The answer says
/// where the call was read from and why another function may have it, in the text
/// and in the JSON.
#[test]
fn a_function_not_proven_the_only_one_is_said_beside_the_level() {
    let Entered {
        file, start, site, ..
    } = entered(crate::locate::MAX_CANDIDATES);
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!(
        (seen.level, seen.missing),
        ("candidate", vec!["base-definition"])
    );
    let text = written(&file, &[site], false);
    let level = format!(
        "    evidence: candidate read from 0x{start:08x}; assumes known-addresses; \
         missing base-definition\n"
    );
    assert!(text.contains(&level), "{text}");
    let reached = format!(
        "    reached from 0x{start:08x}, not proven exclusive (the search left out starts before "
    );
    assert!(text.contains(&reached), "{text}");
    let json = written(&file, &[site], true);
    let object = format!(
        "\"function\": {{\"start\": \"0x{start:08x}\", \"exclusive\": false, \"reason\": \"the search left out starts before "
    );
    assert!(json.contains(&object), "{json}");

    let mut app = App::new();
    let (start, site) = app.function(&[Address(0xba, app.leaf.vmt), BY_EDX, RET]);
    let file = app.package.build();
    let text = written(&file, &[site], false);
    let owner = format!(
        "    evidence: conditional read from 0x{start:08x}; assumes known-addresses\n    function 0x{start:08x}\n"
    );
    assert!(text.contains(&owner), "{text}");
    let json = written(&file, &[site], true);
    let object = format!(
        "\"function\": {{\"start\": \"0x{start:08x}\", \"exclusive\": true, \"reason\": null}}"
    );
    assert!(json.contains(&object), "{json}");
}

/// The text has a line for each address with the first classes of the JSON.
#[test]
fn the_text_joins_the_classes_of_an_address() {
    let mut app = App::new();
    let method = app.methods[1];
    let mut classes = Vec::new();
    for name in ["TA", "TB", "TC", "TD"] {
        let class = app.package.class(Class {
            name: name.as_bytes(),
            parent: app.base.cell,
            methods: &[app.methods[0], method],
            ..Class::default()
        });
        classes.push(format!("{name} at 0x{:08x} (VMT)", class.vmt));
    }
    let (_, site) = app.function(&[TABLE, BY_EDX, RET]);
    let file = app.package.build();
    let text = written(&file, &[site, site], false);
    let lines = [
        "    candidates at offset 0x4: 2 addresses, 6 classes, and the call may reach".to_owned(),
        format!(
            "      0x{method:08x} app.bpl, 5 classes: {} and 2 more\n",
            classes[..3].join(", ")
        ),
        format!(
            "      0x{:08x} app.bpl, 1 class: TLeaf at 0x{:08x} (VMT)\n",
            app.methods[2], app.leaf.vmt
        ),
    ];
    for line in &lines {
        assert_eq!(text.matches(line).count(), 2, "{line} in {text}");
    }
    assert_eq!(text.matches("--json").count(), 1);
    let json = written(&file, &[site], true);
    let order: Vec<_> = ["\"TA\"", "\"TB\"", "\"TC\"", "\"TD\"", "\"TObject\""]
        .map(|name| json.find(name).unwrap())
        .to_vec();
    assert!(order.is_sorted());

    let (file, sites) = many();
    assert!(!written(&file, &sites, false).contains("--json"));
}

/// A function with fewer bytes for each site has its answers before the others,
/// whatever their addresses and sizes.
#[test]
fn the_function_with_more_sites_for_its_size_is_asked_first() {
    let mut app = App::new();
    let (_, one) = app.function(&[TABLE, BY_EDX, Bytes(&[0x90; 8]), RET]);
    let (_, last) = app.function(&[
        TABLE,
        BY_EDX,
        BY_EDX,
        BY_EDX,
        BY_EDX,
        RET,
        Bytes(&[0xcc; 16]),
    ]);
    app.function(&[RET]);
    let file = app.package.build();
    let sites = [one, last - 9, last - 6, last - 3, last];
    let mut alone = false;
    for step in 0..2000 {
        let options = VcallOptions {
            lot: 1,
            session_limits: Some(CfgLimits {
                session_work: step * 10,
                ..CfgLimits::default()
            }),
            ..VcallOptions::default()
        };
        let run = ask(&[&file], &sites, &options);
        let left = |at: usize| run.answers[at].as_ref().unwrap().level == "incomplete";
        let others = (1..sites.len()).any(left);
        assert!(left(0) || !others, "{step}");
        alone |= left(0) && !others;
        if run.report.incomplete.sites == 0 {
            break;
        }
    }
    assert!(alone);
}

/// The function after the last known start waits, since nothing tells its
/// size. Once a quota that only grows refuses work, the ones after are not
/// asked, even one that what is left of the quota would pay for.
#[test]
fn a_spent_quota_ends_the_questions_after_the_small_functions() {
    let mut app = App::new();
    let small = [TABLE, BY_EDX, RET];
    // test ecx, ecx; je to the next one
    let branches = [0x85, 0xc9, 0x74, 0].repeat(100);
    let large = [TABLE, Bytes(&branches), BY_EDX, RET];
    let sites = [&large[..], &small, &small, &small].map(|code| app.function(code).1);
    let file = app.package.build();
    let run = |sites: &[u32], session_work| {
        let options = VcallOptions {
            lot: 1,
            session_limits: Some(CfgLimits {
                session_work,
                ..CfgLimits::default()
            }),
            ..VcallOptions::default()
        };
        ask(&[&file], sites, &options)
    };
    let ask_all = |sites: &[u32], work| run(sites, work).report.incomplete.sites == 0;
    // The places in `sites` by turn.
    let turns = [1, 2, 0, 3];
    let mut fits = false;
    for step in 0..2000 {
        let run = run(&sites, step * 200);
        let left = |at: usize| run.answers[at].as_ref().unwrap().level == "incomplete";
        let answered = turns.iter().take_while(|&&at| !left(at)).count();
        assert!(turns[answered..].iter().all(|&at| left(at)), "{step}");
        assert!(run.report.functions <= answered as u64 + 1);
        // Without the large one, the last one has its answer.
        fits |= answered == 2 && ask_all(&sites[1..], step * 200);
        let Some((stopped, cause)) = run.report.incomplete.lowest else {
            break;
        };
        assert!(cause.spent());
        let lowest = turns[answered..].iter().map(|&at| sites[at]).min();
        assert_eq!(Some(stopped), lowest.map(|site| Va(site.into())));
    }
    assert!(fits);
}

/// A class with an interface whose second stub calls its first virtual method,
/// in a package of its own, and one below it with a call in the application.
struct Across {
    library: Package,
    app: App,
    site: u32,
}

fn across(module: &str) -> Across {
    let mut library = Package::new(module);
    let method = library.method();
    // add eax, -8; jmp method
    let jump = library.jump(&[0x83, 0xc0, 0xf8], method);
    // The same with the first virtual method of the object.
    let stub = library.put(&[
        0x83, 0xc0, 0xf8, 0x50, 0x8b, 0, 0x8b, 0, 0x87, 4, 0x24, 0xc3,
    ]);
    let methods = library.table(&[jump, stub]);
    let interfaces = library.interfaces(&[Interface {
        methods,
        ioffset: 8,
        ..Interface::default()
    }]);
    let base = library.class(Class {
        name: b"TObject",
        interfaces,
        methods: &[method],
        ..Class::default()
    });
    library.class(Class {
        name: b"TObject",
        ..Class::default()
    });
    library.export("@Lib@TBase@", base.vmt);
    let mut app = App::new();
    let parent = app.package.import("lib.bpl", "@Lib@TBase@");
    app.package.class(Class {
        name: b"TBelow",
        parent,
        methods: &app.methods[2..],
        ..Class::default()
    });
    let (_, site) = app.function(&[TABLE, BY_EDX, RET]);
    Across { library, app, site }
}

/// The method of a class below another one of another module is a candidate
/// only if the module given is the one that will be loaded.
#[test]
fn a_candidate_of_another_module_supposes_that_the_module_is_the_one_given() {
    let Across { library, app, site } = across("lib.bpl");
    let (library, file) = (library.build(), app.package.build());
    let below = |seen: &Seen| {
        let code = u64::from(app.methods[2]);
        let known = u64::from(app.leaf.vmt);
        let rows = seen.rows.iter();
        rows.filter(|row| row.0 == 0 && row.1 == code && row.2 != known)
            .count()
    };
    let all = one(&[&file, &library], site, &VcallOptions::default());
    assert_eq!((all.level, below(&all)), ("candidate", 1));
    assert_eq!(all.assumed, ["given-modules"]);
    let refused = one(&[&file, &library], site, &refusing(&["given-modules"]));
    assert_eq!((refused.level, below(&refused)), ("candidate", 0));
    assert_eq!(refused.rows.len() + 1, all.rows.len());
    assert!(refused.assumed.is_empty());
    assert_eq!(refused.missing, ["given-modules", "object-type"]);
    let alone = one(&[&file], site, &VcallOptions::default());
    assert_eq!((below(&alone), alone.assumed.len()), (0, 0));

    // The same of a library that says that it is another module.
    let Across { library, app, site } = across("other.bpl");
    let (library, file) = (library.build(), app.package.build());
    let other = one(&[&file, &library], site, &VcallOptions::default());
    assert_eq!(below(&other), 0);
    assert!(other.assumed.is_empty());
}

/// A file given twice counts once, and two modules with one name tie no class
/// to the other files.
#[test]
fn a_file_given_twice_changes_nothing() {
    let Across { library, app, site } = across("lib.bpl");
    let file = app.package.build();
    let mut twin = library.clone();
    twin.method();
    let (library, twin) = (library.build(), twin.build());
    let options = VcallOptions::default();
    let all = one(&[&file, &library], site, &options);
    let copy = file.clone();
    for files in [
        &[&file[..], &file, &library][..],
        &[&file, &library, &library],
        &[&file, &copy, &library, &copy],
    ] {
        assert_eq!(one(files, site, &options), all);
    }
    let two = one(&[&file, &library, &twin], site, &options);
    assert!(two.assumed.is_empty());
    let images: std::collections::BTreeSet<_> = two.rows.iter().map(|row| row.0).collect();
    assert_eq!(images.len(), 3);
}

/// Most bytes that a site takes when its text is not paid for. The longest is
/// the JSON, which has the key of every field beside the call, its function
/// and the quota.
const TOLD: u64 = 600;

/// What the text and the JSON of `places` take, that of the sites that were
/// paid for and that of the others, whose lines only say the call, its
/// function and the quota.
fn written_and_told(solved: &Solved<'_, '_>, places: &[usize]) -> (u64, u64) {
    let (mut most, mut told) = (0, 0);
    for json in [false, true] {
        let mut written = 0;
        for &at in places {
            let mut out = Vec::new();
            write::write(&mut out, solved, &[at], json).unwrap();
            if solved.lists.is_unpaid(at) {
                told = told.max(out.len() as u64);
            } else {
                written += out.len() as u64;
            }
        }
        most = most.max(written);
    }
    (most, told)
}

/// The work and the memory of the budget that every part shares may end in any
/// of them. The answers are then whole or incomplete, or the run fails before
/// the first, and nothing is written that was not paid for.
#[test]
fn the_work_of_the_budget_may_end_in_any_part() {
    let _direct = crate::vcall::Direct::new();
    let _rest = crate::vcall::entered::Skipped::new();
    let Across { library, app, site } = across("lib.bpl");
    let mut app = app;
    let leaf = app.leaf.vmt;
    let (_, exact) = app.function(&[Address(0xba, leaf), BY_EDX, RET]);
    let (library, file) = (library.build(), app.package.build());
    let sites: Vec<_> = [site, exact].map(|site| Va(site.into())).to_vec();
    let run = |work: u64, memory_bytes: u64| {
        let mut free = Budget::default();
        let images = [&file, &library].map(|file| PeView::parse(file, &mut free).unwrap());
        let views: Vec<_> = images.iter().collect();
        let mut budget = Budget::new(crate::Limits {
            work,
            memory_bytes,
            ..free.limits()
        });
        // What is read after the last answer has tests of its own.
        let options = refusing(&["indexed-owners", "called-start"]);
        let answers = solve(
            &views,
            &sites,
            &options,
            &mut budget,
            |report, solved, places| {
                let (written, told) = written_and_told(solved, places);
                let (traced, lists) = (&solved.traced, &solved.lists);
                assert!(written <= solved.paid(), "{written} for {}", solved.paid());
                assert!(told <= TOLD, "{told}");
                let answers: Vec<_> = places
                    .iter()
                    .map(|&at| {
                        let facts = traced.sites[at].1.facts.as_ref().unwrap();
                        let answer = Answer::of(&solved.place(at), facts);
                        let rows = answer.lists.iter().map(|list| lists.rows(list).len());
                        (answer.level, rows.sum::<usize>())
                    })
                    .collect();
                Ok((answers, report.incomplete.sites, lists.named_modules()))
            },
        );
        (answers.unwrap(), budget.used())
    };
    let free = 1 << 40;
    let ((whole, ..), needed) = run(free, free);
    // The last units are for writing the last answer.
    assert_eq!(run(needed.work - 1, free).0.1, 1);
    // Some of all the quotas, and between two that name another number of
    // images, each one, so that some end among the names.
    let limits = |needed: u64, named: &dyn Fn(u64) -> usize| {
        let step = needed as usize / 1500 + 1;
        let mut limits: Vec<_> = (0..=needed).step_by(step).chain([needed]).collect();
        let names: Vec<_> = limits.iter().map(|&limit| named(limit)).collect();
        for at in 1..names.len() {
            if names[at - 1] != names[at] {
                limits.extend(limits[at - 1] + 1..limits[at]);
            }
        }
        limits
    };
    let works = limits(needed.work, &|work| run(work, free).0.2);
    let memories = limits(needed.memory_bytes, &|memory| run(free, memory).0.2);
    let works = works.into_iter().map(|work| (work, free));
    let memories = memories.into_iter().map(|memory| (free, memory));
    let mut seen = std::collections::BTreeSet::new();
    let mut named = [0; 2];
    for (work, memory) in works.chain(memories) {
        let (answers, incomplete, names) = run(work, memory).0;
        let left = answers
            .iter()
            .filter(|&&answer| answer == (Level::Incomplete, 0));
        assert_eq!(left.count() as u64, incomplete);
        for (answer, whole) in answers.iter().zip(&whole) {
            assert!(answer.0 == Level::Incomplete || answer == whole);
        }
        seen.insert(incomplete);
        named[usize::from(work == free)] += u32::from(names == 1);
    }
    assert_eq!(seen.into_iter().collect::<Vec<_>>(), [0, 1, 2]);
    assert!(named.iter().all(|&some| some > 0), "{named:?}");
}

/// The text and the JSON of one answer say the same of what it assumes, of
/// what it lacks and of the calls before it.
#[test]
fn the_text_and_the_json_show_every_assumption() {
    let mut app = App::new();
    let (_, site) = app.function(&[
        Bytes(&[0x53]),
        Address(0xbb, app.leaf.vmt),
        UNKNOWN_CALL,
        BY_EBX,
        Bytes(&[0x5b]),
        RET,
    ]);
    let file = app.package.build();
    let text = written(&file, &[site], false);
    assert!(text.contains(
        ", past calls that may not return (returns); assumes abi-assumed, known-addresses\n"
    ));
    let json = written(&file, &[site], true);
    for line in [
        "\"evidence\": \"conditional\"",
        "\"targets\": [\n",
        "\"candidates\": []",
        "\"assumptions\": [\"abi-assumed\", \"known-addresses\"]",
        "\"missing\": []",
        "\"reach\": [\"returns\"]",
    ] {
        assert!(json.contains(line), "{line} in {json}");
    }
    let mut app = App::new();
    let (_, site) = app.function(&[TABLE, BY_EDX, RET]);
    let file = app.package.build();
    assert!(written(&file, &[site], false).contains("; missing object-type\n"));
    assert!(written(&file, &[site], true).contains("\"missing\": [\"object-type\"]"));
}

/// Two images may have code at one address, and one class two tables that lead
/// to one method.
#[test]
fn the_text_counts_the_addresses_of_each_module_and_each_class_once() {
    let Across {
        library, mut app, ..
    } = across("lib.bpl");
    app.package.import("kernel32.dll", "Sleep");
    app.package.import("rtl.bpl", "@System@@Halt$qqrv");
    let (_, any) = app.function(&[TABLE, Site(&[0xff, 0x12]), RET]);
    let (library, file) = (library.build(), app.package.build());
    let mut budget = Budget::default();
    let images = [&file, &library].map(|file| PeView::parse(file, &mut budget).unwrap());
    let views: Vec<_> = images.iter().collect();
    let sites = [Va(any.into())];
    let mut out = Vec::new();
    run_vcall(
        &mut out,
        &views,
        &sites,
        &VcallOptions::default(),
        &mut budget,
    )
    .unwrap();
    let text = String::from_utf8(out).unwrap();
    let method = app.methods[0];
    for line in [
        format!("      0x{method:08x} app.bpl, 2 classes: "),
        format!("      0x{method:08x} lib.bpl, 1 class: TObject at "),
        "; more may exist (other-modules; not given rtl.bpl)".to_owned(),
    ] {
        assert!(text.contains(&line), "{line} in {text}");
    }
}

/// Nothing of the file ends the table of this class, so its slot may be past
/// the end.
#[test]
fn a_table_without_an_end_has_no_proven_target() {
    let mut app = App::new();
    let method = app.methods[0];
    let class = app.package.class(Class {
        name: b"TEndless",
        endless: true,
        methods: &[method, method],
        ..Class::default()
    });
    app.package.dword(0);
    let (_, site) = app.function(&[Address(0xba, class.vmt), BY_EDX, RET]);
    let file = app.package.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!((seen.level, seen.rows.len()), ("candidate", 1));
    assert_eq!(seen.missing, ["table-end"]);
    for json in [false, true] {
        assert!(
            written(&file, &[site], json).contains(", end of the table unknown"),
            "json {json}"
        );
    }
}

/// The code of a function may lie around that of another one.
#[test]
fn a_function_in_two_pieces_is_asked_once() {
    let mut app = App::new();
    // jmp to `last`, over the function of 6 bytes at the next aligned address
    let (outer, first) = app.function(&[TABLE, BY_EDX, Bytes(&[0xeb, 9])]);
    let (inner, middle) = app.function(&[TABLE, BY_EDX, RET]);
    app.package.align();
    let last = app.package.put(&[0xff, 0x50, 4, 0xc3]);
    assert_eq!(last, first + 5 + 9);
    let file = app.package.build();
    let run = ask(&[&file], &[first, middle, last], &VcallOptions::default());
    let functions = run
        .answers
        .iter()
        .map(|seen| seen.as_ref().unwrap().function);
    let functions: Vec<_> = functions.collect();
    assert_eq!(
        functions,
        [outer, inner, outer].map(|start| Some(Va(start.into())))
    );
    assert_eq!(run.report.functions, 2);
}

/// Three classes, of which two have one method in the slot, give two addresses
/// in order, whatever the order of the classes, and one without the slot is
/// counted.
#[test]
fn the_text_orders_the_addresses_of_every_class() {
    let mut app = App::new();
    let [_, second, third] = app.methods;
    let vmts = [third, second, third].map(|method| {
        let class = Class {
            name: b"TOne",
            methods: &[method, method],
            ..Class::default()
        };
        app.package.class(class).vmt
    });
    // test eax, eax; mov edx, vmt; je to the next one
    let step = |vmt| [Address(0xba, vmt), Bytes(&[0x85, 0xc0, 0x74, 5])];
    let [a, b, c] = vmts;
    let (_, site) = app.function(
        &[step(a), step(b)]
            .concat()
            .into_iter()
            .chain([Address(0xba, c), BY_EDX, RET])
            .collect::<Vec<_>>(),
    );
    let (_, any) = app.function(&[TABLE, BY_EDX, RET]);
    let file = app.package.build();
    let text = written(&file, &[site], false);
    assert!(text.contains(": 2 addresses, 3 classes\n"), "{text}");
    let at = |method: u32| {
        text.find(&format!("      0x{method:08x} app.bpl, "))
            .unwrap()
    };
    assert!(at(second) < at(third), "{text}");
    assert!(written(&file, &[any], false).contains("; 1 table has no such slot\n"));
}

/// Calls that read the same tables at the same offset share one list.
#[test]
fn a_list_is_read_once_for_every_site() {
    let mut app = App::new();
    for _ in 0..200 {
        app.package.class(Class {
            name: b"TMany",
            parent: app.base.cell,
            methods: &app.methods[..2],
            ..Class::default()
        });
    }
    let sites = [(); 3].map(|()| app.function(&[TABLE, BY_EDX, RET]).1);
    let file = app.package.build();
    let rows = |sites: &[u32]| {
        let mut budget = Budget::default();
        let image = PeView::parse(&file, &mut budget).unwrap();
        let sites: Vec<_> = sites.iter().map(|&site| Va(site.into())).collect();
        let options = VcallOptions::default();
        solve(&[&image], &sites, &options, &mut budget, |_, solved, _| {
            Ok(solved.lists.written())
        })
        .unwrap()
    };
    assert!(rows(&sites[..1]) > 200);
    assert_eq!(rows(&sites), rows(&sites[..1]));
}

/// Two interfaces of a class may lead to one method, by a table that ends and
/// by one that may not. The row of both says the latter.
#[test]
fn a_method_of_two_interfaces_keeps_the_doubt_of_one() {
    let mut app = App::new();
    let method = app.methods[0];
    // add eax, -8; jmp method
    let jump = app.package.jump(&[0x83, 0xc0, 0xf8], method);
    // What comes after this table is of another class.
    let open = app.package.table(&[jump, jump]);
    app.package.class(Class {
        name: b"TOther",
        ..Class::default()
    });
    let ended = app.package.table(&[jump, jump]);
    let interfaces = [ended, open].map(|methods| Interface {
        methods,
        ioffset: 8,
        ..Interface::default()
    });
    let interfaces = app.package.interfaces(&interfaces);
    app.package.class(Class {
        name: b"TTwice",
        interfaces,
        ..Class::default()
    });
    let (_, site) = app.function(&[TABLE, BY_EDX, RET]);
    let text = written(&app.package.build(), &[site], false);
    assert!(
        text.contains(" (interface, end of the table unknown)"),
        "{text}"
    );
}

/// What the run for `sites` writes, and the work and the memory of the run.
fn spent(files: &[&[u8]], sites: &[u32], json: bool, limits: crate::Limits) -> (Vec<u8>, u64, u64) {
    let mut free = Budget::default();
    let images = files.iter().map(|file| PeView::parse(file, &mut free));
    let images: Vec<_> = images.map(Result::unwrap).collect();
    let views: Vec<_> = images.iter().collect();
    let sites: Vec<_> = sites.iter().map(|&site| Va(site.into())).collect();
    let options = VcallOptions {
        json,
        ..VcallOptions::default()
    };
    let mut budget = Budget::new(limits);
    let mut out = Vec::new();
    // A run that fails has written nothing.
    let done = run_vcall(&mut out, &views, &sites, &options, &mut budget);
    assert!(done.is_ok() || out.is_empty());
    let used = budget.used();
    (out, used.work, used.memory_bytes)
}

/// A package with long names and a call of each kind that has a text of its
/// own, and one that it imports from and that is not given.
fn wordy() -> (Vec<u8>, Vec<u32>) {
    let mut app = App::new();
    let long = "x".repeat(4000);
    app.package
        .import(&format!("{}.bpl", &long[..200]), "@Unit@Name$qqrv");
    app.package
        .export(&format!("@App@{long}\u{7f}$qqrv"), app.methods[1]);
    for at in 0..40 {
        let name = [b'A' + at % 26; 240];
        app.package.class(Class {
            name: &name[..if at % 2 == 0 { 240 } else { 3 }],
            parent: app.base.cell,
            methods: &app.methods[..2],
            ..Class::default()
        });
    }
    let (base, leaf) = (app.base.vmt, app.leaf.vmt);
    let guarded = [
        Bytes(&[0x53]),
        Address(0xbb, leaf),
        UNKNOWN_CALL,
        BY_EBX,
        Bytes(&[0x5b, 0xc3]),
    ];
    let either = [
        Bytes(&[0x85, 0xc0]),
        Address(0xba, base),
        Bytes(&[0x74, 5]),
        Address(0xba, leaf),
        BY_EDX,
        RET,
    ];
    let codes: [&[Code<'_>]; 6] = [
        &[TABLE, BY_EDX, RET],
        &[Site(&[0xff, 0x50, 4]), RET],
        &[Site(&[0xff, 0x52, 4]), RET],
        &guarded,
        &either,
        &[TABLE, Site(&[0xc3])],
    ];
    let sites = codes.map(|code| app.function(code).1);
    (app.package.build(), sites.to_vec())
}

/// Every byte is paid for, at a price that is the same in both formats.
#[test]
fn a_copy_of_an_answer_costs_its_bytes_in_either_format() {
    let (file, sites) = wordy();
    let limits = Budget::default().limits();
    for site in sites {
        let extra = [false, true].map(|json| {
            let run = |copies| spent(&[&file], &vec![site; copies], json, limits);
            let (few, many) = (run(100), run(300));
            (many.1 - few.1, (many.0.len() - few.0.len()) as u64)
        });
        let [(short, text), (long, object)] = extra;
        assert_eq!(short, long);
        let bytes = text.max(object);
        // 512 bytes for what the lists decide, 256 for what enters the function,
        // the name of the module not given and what sorting the copies and the
        // rows takes.
        assert!(
            (bytes..bytes + 200 * 1210).contains(&short),
            "{short} for {bytes}"
        );
    }
}

/// No quota lets a row out that was not paid for. What says that a site has no
/// answer is short, whatever its answer would be.
#[test]
fn every_row_is_paid_for_whatever_quota_ends_the_run() {
    let (file, sites) = wordy();
    let library = across("lib.bpl").library.build();
    let sites = sites.repeat(10);
    let free = Budget::default().limits();
    for json in [false, true] {
        let run = |limits| spent(&[&file, &library], &sites, json, limits);
        let (_, work, memory) = run(free);
        let works = (0..work).step_by(work as usize / 100);
        let memories = (0..memory).step_by(memory as usize / 100);
        let works = works.map(|work| crate::Limits { work, ..free });
        let memories = memories.map(|memory_bytes| crate::Limits {
            memory_bytes,
            ..free
        });
        let mut some = 0;
        for limits in works.chain(memories) {
            let (out, used, _) = run(limits);
            let left = TOLD * sites.len() as u64;
            assert!(out.len() as u64 <= used + left, "{} for {used}", out.len());
            some += u32::from(out.len() as u64 > left);
        }
        assert!(some > 10);
    }
}

/// The rows go out one at a time, so the memory of an answer is that of its
/// lists.
#[test]
fn an_answer_is_never_whole_in_memory() {
    struct Largest(usize, usize);
    impl std::io::Write for Largest {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.0 = self.0.max(bytes.len());
            self.1 += bytes.len();
            Ok(bytes.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let (file, sites) = wordy();
    for json in [false, true] {
        let mut budget = Budget::default();
        let image = PeView::parse(&file, &mut budget).unwrap();
        let options = VcallOptions {
            json,
            ..VcallOptions::default()
        };
        let mut out = Largest(0, 0);
        run_vcall(
            &mut out,
            &[&image],
            &[Va(sites[0].into())],
            &options,
            &mut budget,
        )
        .unwrap();
        // One name of the file, with its escapes.
        assert!(
            out.0 < 5000 && (!json || out.1 > 100_000),
            "{} of {}",
            out.0,
            out.1
        );
    }
}

/// Every quota that left sites without an answer has its count.
#[test]
fn the_report_counts_the_sites_of_each_quota() {
    let (file, sites) = many();
    let mut seen = 0;
    for step in 0..400 {
        let options = VcallOptions {
            session_limits: Some(CfgLimits {
                session_work: step * 50,
                ..CfgLimits::default()
            }),
            ..VcallOptions::default()
        };
        let report = ask(&[&file], &sites, &options).report;
        let counts: u64 = report
            .incomplete
            .quotas
            .iter()
            .map(|&(_, sites)| sites)
            .sum();
        assert_eq!(counts, report.incomplete.sites);
        let first = report.incomplete.lowest.map(|(_, cause)| cause);
        assert_eq!(
            report.incomplete.quotas.first().map(|&(cause, _)| cause),
            first
        );
        seen = seen.max(counts);
    }
    assert!(seen > 1);
}

/// A number is the address of a VMT only when it follows the image to where
/// it is loaded.
#[test]
fn a_number_without_a_relocation_is_no_vmt() {
    for (fixed, damaged, relocated, level) in [
        (false, false, [true, true], "conditional"),
        (false, false, [true, false], "unknown"),
        (false, false, [false, true], "unknown"),
        (true, false, [false, false], "conditional"),
        (false, true, [true, true], "unknown"),
    ] {
        let mut app = App::new();
        let leaf = app.leaf.vmt;
        let load = |relocated| match relocated {
            true => vec![Address(0xba, leaf)],
            false => vec![Address(0xba, 0)],
        };
        // test eax, eax; mov edx, leaf; je over the next one
        let code = [
            vec![Bytes(&[0x85, 0xc0])],
            load(relocated[0]),
            vec![Bytes(&[0x74, 5])],
            load(relocated[1]),
            vec![BY_EDX, RET],
        ];
        let (start, site) = app.function(&code.concat());
        for (at, relocated) in [start + 3, start + 10].into_iter().zip(relocated) {
            if !relocated {
                app.package.patch(at, leaf);
                app.package.leave_unrelocated(at);
            }
        }
        app.package.fixed = fixed;
        app.package.damaged_relocations = damaged;
        let file = app.package.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        assert_eq!(seen.level, level, "{fixed} {damaged} {relocated:?}");
        assert_eq!(seen.rows.len(), usize::from(level == "conditional"));
    }
}

/// The loader does not leave the address in a dword that it changes twice or
/// in part, nor in one of an image without a table that may still move. One
/// such entry anywhere takes the proof from every address of the image.
#[test]
fn an_unsound_relocation_table_proves_no_vmt() {
    type Change = fn(&mut Package, u32);
    let changes: [(Change, &str); 9] = [
        (|_, _| {}, "conditional"),
        (|app, at| app.relocate(at), "unknown"),
        (|app, at| app.relocate(at + 1), "unknown"),
        (|app, at| app.relocate(at + 3), "unknown"),
        (|app, at| app.relocate(at + 4), "conditional"),
        // IMAGE_REL_BASED_HIGH
        (|app, at| app.relocate_as(at, 1), "unknown"),
        (|app, at| app.relocate_as(at + 8, 1), "unknown"),
        // IMAGE_REL_BASED_ABSOLUTE, which is only padding
        (|app, at| app.relocate_as(at, 0), "conditional"),
        (|app, _| (app.fixed, app.unmarked) = (true, true), "unknown"),
    ];
    for (number, (change, level)) in changes.into_iter().enumerate() {
        let mut app = App::new();
        let load = Address(0xba, app.leaf.vmt);
        let (start, site) = app.function(&[load, BY_EDX, RET, Bytes(&[0; 16])]);
        change(&mut app.package, start + 1);
        let file = app.package.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        assert_eq!(seen.level, level, "{number}");
        assert_eq!(
            seen.rows.len(),
            usize::from(level == "conditional"),
            "{number}"
        );
    }
}

/// The call reads its target from the slot of the class, so the class is known
/// and the target is not when the image may move without the slot. Another slot
/// changes nothing, and neither does a slot past the end of the table.
#[test]
fn a_slot_without_a_relocation_has_no_proven_target() {
    let relocation = vec!["slot-relocation"];
    for (left, offset, fixed, level, missing) in [
        (None, 4, false, "conditional", vec![]),
        (Some(4), 4, false, "candidate", relocation.clone()),
        (Some(4), 0, false, "conditional", vec![]),
        (Some(0), 4, false, "conditional", vec![]),
        (Some(0), 0, false, "candidate", relocation),
        (None, 0x40, false, "unknown", vec!["slot"]),
        (Some(4), 0x40, false, "unknown", vec!["slot"]),
        (Some(4), 4, true, "conditional", vec![]),
    ] {
        let mut app = App::new();
        let vmt = app.leaf.vmt;
        let call = [0xff, 0x52, offset];
        let (_, site) = app.function(&[Address(0xba, vmt), Site(&call), RET]);
        if let Some(slot) = left {
            app.package.leave_unrelocated(vmt + slot);
        }
        app.package.fixed = fixed;
        let file = app.package.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        let what = format!("{left:?} {offset} {fixed}");
        assert_eq!((seen.level, seen.missing), (level, missing), "{what}");
        assert_eq!(seen.rows.len(), usize::from(offset != 0x40), "{what}");
    }
}

/// The method of another package is behind a jump whose address has to follow the
/// image too. Nothing else that the code of a method has at the same place does.
#[test]
fn a_jump_to_an_import_needs_a_relocation() {
    for (is_import, left, fixed, moves) in [
        (true, false, false, false),
        (true, true, false, true),
        (false, true, false, false),
        (true, true, true, false),
    ] {
        let mut app = App::new();
        let slot = app.package.import("far.bpl", "@Far@TFar@Draw$qqrv");
        app.package.align();
        // jmp [slot], or that of a variable
        let jump = app.package.put(&[0xff, 0x25]);
        app.package
            .pointer(if is_import { slot } else { app.leaf.vmt });
        let class = Class {
            name: b"TJump",
            methods: &[jump],
            ..Class::default()
        };
        let vmt = app.package.class(class).vmt;
        let (_, site) = app.function(&[Address(0xba, vmt), Site(&[0xff, 0x12]), RET]);
        if left {
            app.package.leave_unrelocated(jump + 2);
        }
        app.package.fixed = fixed;
        let seen = one(&[&app.package.build()], site, &VcallOptions::default());
        let missing: &[&str] = if moves { &["slot-relocation"] } else { &[] };
        let what = format!("{is_import} {left} {fixed}");
        assert_eq!(seen.missing, missing, "{what}");
        assert_eq!(seen.level == "candidate", moves, "{what}");
        assert_eq!(seen.rows, [(0, jump.into(), vmt.into())], "{what}");
    }
}

/// Of two known classes, only the slot of one that has a method there counts,
/// whichever the code loads first and whichever comes first in the file.
#[test]
fn a_slot_past_the_end_of_one_table_needs_no_relocation() {
    for turn in 0..8 {
        let [left, long_first, loads_long_first] = [1, 2, 4].map(|bit| turn & bit != 0);
        let mut app = App::new();
        let methods = [app.methods[0]; 12];
        let mut class = |long: bool| {
            let (name, methods) = match long {
                true => (&b"TLong"[..], &methods[..]),
                false => (&b"TShort"[..], &methods[..2]),
            };
            let class = Class {
                name,
                methods,
                ..Class::default()
            };
            app.package.class(class).vmt
        };
        let classes = [class(long_first), class(!long_first)];
        let long = classes[usize::from(!long_first)];
        let [one_way, other] = match loads_long_first == long_first {
            true => classes,
            false => [classes[1], classes[0]],
        };
        // test eax, eax; mov edx, one; je over the next one
        let code = [
            Bytes(&[0x85, 0xc0]),
            Address(0xba, one_way),
            Bytes(&[0x74, 5]),
            Address(0xba, other),
            Site(&[0xff, 0x52, 0x28]),
            RET,
        ];
        let (_, site) = app.function(&code);
        if left {
            app.package.leave_unrelocated(long + 0x28);
        }
        let file = app.package.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        let missing = match left {
            false => vec!["slot"],
            true => vec!["slot", "slot-relocation"],
        };
        assert_eq!((seen.level, seen.missing), ("candidate", missing), "{turn}");
        let row = (0, app.methods[0].into(), long.into());
        assert_eq!(seen.rows, [row], "{turn}");
    }
}

/// Of two known classes with the slot, one that does not follow the image is
/// enough to leave the target without a proof, by either order of the code.
#[test]
fn a_slot_of_either_known_class_needs_a_relocation() {
    for turn in 0..8 {
        let [base_left, leaf_left, leaf_first] = [1, 2, 4].map(|bit| turn & bit != 0);
        let mut app = App::new();
        let (base, leaf) = (app.base.vmt, app.leaf.vmt);
        let [one_way, other] = if leaf_first {
            [leaf, base]
        } else {
            [base, leaf]
        };
        // test eax, eax; mov edx, one; je over the next one
        let code = [
            Bytes(&[0x85, 0xc0]),
            Address(0xba, one_way),
            Bytes(&[0x74, 5]),
            Address(0xba, other),
            BY_EDX,
            RET,
        ];
        let (_, site) = app.function(&code);
        for (vmt, left) in [(base, base_left), (leaf, leaf_left)] {
            if left {
                app.package.leave_unrelocated(vmt + 4);
            }
        }
        let file = app.package.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        let (level, missing) = match base_left || leaf_left {
            false => ("conditional", vec![]),
            true => ("candidate", vec!["slot-relocation"]),
        };
        assert_eq!((seen.level, seen.missing), (level, missing), "{turn}");
        assert_eq!(seen.rows.len(), 2, "{turn}");
    }
}

/// With more definitions than the flow lists, an answer without a table says
/// so, whatever the definitions are.
#[test]
fn a_register_with_too_many_definitions_is_said() {
    let step = format!("edx has more than {DEFINITIONS} definitions at the call");
    for loads_table in [false, true] {
        for definitions in [DEFINITIONS, DEFINITIONS + 1] {
            let mut app = App::new();
            let vmt = [Address(0xba, app.leaf.vmt)];
            let load = if loads_table { &[TABLE][..] } else { &vmt };
            let length = if loads_table { 2 } else { 5 };
            let mut code = load.to_vec();
            // test eax, eax; je over the next one
            let skip = [0x85, 0xc0, 0x74, length];
            for _ in 1..definitions {
                code.push(Bytes(&skip));
                code.extend_from_slice(load);
            }
            code.extend([BY_EDX, RET]);
            let (_, site) = app.function(&code);
            let file = app.package.build();
            let seen = one(&[&file], site, &VcallOptions::default());
            let text = written(&file, &[site], false);
            let json = written(&file, &[site], true);
            let many = definitions > DEFINITIONS;
            assert_eq!(seen.level == "unknown", many, "{text}");
            assert_eq!(text.contains(&format!("    {step}\n")), many, "{text}");
            assert_eq!(json.contains(&format!("\"steps\": [\"{step}\"]")), many);
            if many {
                assert_eq!(seen.missing, ["base-definition"]);
            }
        }
    }
}

/// Without a flow that states what the registers hold, the answer says why.
#[test]
fn a_call_in_an_unexplained_flow_says_what_the_flow_lacks() {
    for (before, why) in [
        // pop dword fs:[0], as after @ClassCreate in a constructor
        (
            &[0x64, 0x8f, 5, 0, 0, 0, 0][..],
            "(it links or unlinks an exception frame that it does not hold, as a class constructor does)",
        ),
        // test ecx, ecx; je over ud2
        (
            &[0x85, 0xc9, 0x74, 2, 0x0f, 0x0b],
            "(it has a trap, and what runs after it is not known)",
        ),
        // test ecx, ecx; je over push eax; ret
        (
            &[0x85, 0xc9, 0x74, 2, 0x50, 0xc3],
            "(it or a routine that it calls may return to another address than the one after the call)",
        ),
        // test ecx, ecx; je over push [ecx]; ret
        (
            &[0x85, 0xc9, 0x74, 3, 0xff, 0x31, 0xc3],
            "(two of its paths leave different stack pointers)",
        ),
        // test ecx, ecx; je over retf
        (
            &[0x85, 0xc9, 0x74, 1, 0xcb],
            "(it goes to another code segment, and what runs there is not known)",
        ),
    ] {
        let mut app = App::new();
        let (start, site) = app.function(&[Bytes(before), TABLE, BY_EDX, RET]);
        let file = app.package.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        assert_eq!((seen.level, seen.missing), ("unknown", vec!["exact-flow"]));
        let step = format!("the flow of 0x{start:08x} does not say what the register holds {why}");
        let text = written(&file, &[site], false);
        assert!(text.contains(&format!("    {step}\n")), "{step} in {text}");
        let json = written(&file, &[site], true);
        assert!(
            json.contains(&format!("\"steps\": [\"{step}\"]")),
            "{step} in {json}"
        );
    }
}

/// A call in a function that calls a routine that returns with an exception frame that it links
/// is left without what the registers hold, and the answer says why.
#[test]
fn a_call_in_a_function_refused_for_a_linked_frame_says_why() {
    for links in [false, true] {
        let mut app = App::new();
        // mov fs:[0], esp; ret, or ret alone
        let link: &[u8] = &[0x64, 0x89, 0x25, 0, 0, 0, 0, 0xc3];
        let routine = if links { link } else { &[0xc3] };
        let (called, _) = put(&mut app.package, &[Bytes(routine)]);
        let known = [Call(called), Address(0xba, app.leaf.vmt), BY_EDX, RET];
        let (start, site) = app.function(&known);
        let file = app.package.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        let step = format!(
            "the flow of 0x{start:08x} does not say what the register holds \
             (a routine that it calls may return with an exception frame that it links, return to \
             another address or write in any place of the stack)"
        );
        let text = written(&file, &[site], false);
        let json = written(&file, &[site], true);
        assert_eq!(text.contains(&format!("    {step}\n")), links, "{text}");
        assert_eq!(
            json.contains(&format!("\"steps\": [\"{step}\"]")),
            links,
            "{json}"
        );
        if links {
            assert_eq!((seen.level, seen.missing), ("unknown", vec!["exact-flow"]));
            assert!(seen.rows.is_empty(), "{text}");
        } else {
            assert_eq!(seen.level, "conditional", "{text}");
        }
    }
}

/// Adds a function with the form of a class constructor and `inner` between its halves. The
/// routine that links its exception frame is an import.
fn constructor(app: &mut App, inner: &[Code<'_>]) -> (u32, u32) {
    let code = [&framed(&mut app.package, inner)[..], &[RET]].concat();
    app.function(&code)
}

/// The code of that function up to its `ret`.
fn framed<'c>(package: &mut Package, inner: &[Code<'c>]) -> Vec<Code<'c>> {
    let slot = package.import("rtl.bpl", "@System@@ClassCreate$qqrv");
    apart(package);
    let create = package.put(&[0xff, 0x25]);
    package.pointer(slot);
    let after = package.method();
    let start = [
        // push ebx; push esi; test dl, dl; je over the call; add esp, -10h
        Bytes(&[0x53, 0x56, 0x84, 0xd2, 0x74, 8, 0x83, 0xc4, 0xf0]),
        Call(create),
        // mov bl, dl; mov esi, eax
        Bytes(&[0x8a, 0xda, 0x8b, 0xf0]),
    ];
    let end = [
        // test bl, bl; je over the next four; mov eax, esi
        Bytes(&[0x84, 0xdb, 0x74, 17, 0x8b, 0xc6]),
        Call(after),
        // pop dword fs:[0]; add esp, 0Ch; mov eax, esi; pop esi; pop ebx
        Bytes(&[0x64, 0x8f, 5, 0, 0, 0, 0, 0x83, 0xc4, 0x0c]),
        Bytes(&[0x8b, 0xc6, 0x5e, 0x5b]),
    ];
    [&start, inner, &end].concat()
}

/// What a position of the stack holds inside a class constructor assumes the same frame, whatever
/// else it rests on, and a session that refuses it has no answer.
#[test]
fn a_stack_position_inside_a_constructor_assumes_its_frame() {
    let mut app = App::new();
    let slot = app.package.import("rtl.bpl", "@System@@ClassCreate$qqrv");
    let create = app.package.put(&[0xff, 0x25]);
    app.package.pointer(slot);
    let after = app.package.method();
    let (start, _) = app.function(&[
        // push ebp; mov ebp, esp; push ecx; push ebx; push esi; test dl, dl; je over the call;
        // add esp, -10h
        Bytes(&[
            0x55, 0x8b, 0xec, 0x51, 0x53, 0x56, 0x84, 0xd2, 0x74, 8, 0x83, 0xc4, 0xf0,
        ]),
        Call(create),
        // mov bl, dl; mov [ebp-4], eax; mov esi, [ebp-4]
        Bytes(&[0x8a, 0xda, 0x89, 0x45, 0xfc, 0x8b, 0x75, 0xfc]),
        // test bl, bl; je over the next four; mov eax, esi
        Bytes(&[0x84, 0xdb, 0x74, 17, 0x8b, 0xc6]),
        Call(after),
        // pop dword fs:[0]; add esp, 0Ch
        Bytes(&[0x64, 0x8f, 5, 0, 0, 0, 0, 0x83, 0xc4, 0x0c]),
        // mov eax, esi; pop esi; pop ebx; pop ecx; pop ebp; ret
        Bytes(&[0x8b, 0xc6, 0x5e, 0x5b, 0x59, 0x5d, 0xc3]),
    ]);
    let file = app.package.build();
    let query = LocalQuery {
        function: Va(start.into()),
        load: Va(u64::from(start) + 23),
    };
    let ask = |accepted| {
        let mut budget = Budget::default();
        let image = PeView::parse(&file, &mut Budget::default()).unwrap();
        let mut analysis = Analysis::new(&image, &mut budget).supposing(accepted);
        analysis.locals(&[query]).unwrap()[0]
    };
    let frame = ProgramSet::of(Supposition::ConstructorFrame);
    let found = ask(ProgramSet::ALL);
    assert_eq!(found.position(), Some(-8));
    let sites = found.assert_under(HypothesisSet::ALL, ProgramSet::ALL);
    let store = LocalSite::Stored(Va(u64::from(start) + 20), StoredFrom::Register(EAX));
    assert_eq!(sites.unwrap().single(), Some(store));
    let DefEvidence::Proven { program, .. } = found.evidence() else {
        panic!("{:?}", found.evidence());
    };
    assert!(frame.is_subset(program));
    let others = Supposition::ALL.into_iter().map(ProgramSet::of);
    let others = others.filter(|&one| one != frame);
    let others = others.fold(ProgramSet::EMPTY, ProgramSet::union);
    assert_eq!(found.assert_under(HypothesisSet::ALL, others), None);
    assert!(ask(ProgramSet::EMPTY).refusal().is_some());
}

/// What is said of a register inside a class constructor assumes that its end unlinks the frame
/// that the RTL linked, so no answer there is proven. Refusing it leaves what the flow alone says.
#[test]
fn an_answer_inside_a_constructor_assumes_its_frame() {
    let mut app = App::new();
    let known = [Address(0xba, app.leaf.vmt), BY_EDX];
    // mov eax, esi
    let object = [Bytes(&[0x8b, 0xc6]), TABLE, BY_EDX];
    let of_leaf = vec![app.row(2, app.leaf)];
    let any = both(&app);
    let asked = [
        (constructor(&mut app, &known), "conditional", of_leaf),
        (constructor(&mut app, &object), "candidate", any),
    ];
    let file = app.package.build();
    let others: Vec<_> = Assumptions::ALL
        .names()
        .filter(|name| !["constructor-frame", "known-addresses"].contains(name))
        .collect();
    for ((start, site), level, rows) in asked {
        let seen = one(&[&file], site, &VcallOptions::default());
        assert_eq!((seen.level, &seen.rows), (level, &rows));
        assert_eq!(seen.assumed, ["constructor-frame"]);
        assert_eq!(seen.function, Some(Va(start.into())));
        assert_eq!(one(&[&file], site, &refusing(&others)), seen);
        let refused = refusing(&["constructor-frame"]);
        let without = one(&[&file], site, &refused);
        assert_eq!((without.level, without.form), ("unknown", "unknown"));
        assert_eq!(without.missing, ["exact-flow"]);
        assert!(without.assumed.is_empty() && without.rows.is_empty());
        let assumed = [
            (false, "assumes constructor-frame, known-addresses"),
            (
                true,
                "\"assumptions\": [\"constructor-frame\", \"known-addresses\"]",
            ),
        ];
        for (json, line) in assumed {
            let text = written(&file, &[site], json);
            assert!(text.contains(line), "{line} in {text}");
        }
    }
}

/// An answer that says nothing of the register assumes nothing, inside a class constructor too.
#[test]
fn an_answer_without_the_register_does_not_assume_the_frame_of_a_constructor() {
    let mut app = App::new();
    let inner = [UNKNOWN_CALL, Address(0xba, app.leaf.vmt), BY_EDX];
    let (_, site) = constructor(&mut app, &inner);
    let file = app.package.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert!(seen.reach);
    assert_eq!(seen.assumed, ["constructor-frame"]);
    let refused = one(&[&file], site, &refusing(&["returns"]));
    assert_eq!(
        (refused.level, refused.missing),
        ("unknown", vec!["returns"])
    );
    assert!(refused.assumed.is_empty(), "{:?}", refused.assumed);
}

/// The register of such a call may hold the table of an interface too, which
/// the list does not have.
#[test]
fn the_list_of_a_class_reference_says_that_it_has_no_interface() {
    let mut app = App::new();
    let (_, reference) = app.function(&[Site(&[0xff, 0x50, 4]), RET]);
    let (_, object) = app.function(&[TABLE, BY_EDX, RET]);
    let file = app.package.build();
    for (site, text, json) in [
        (
            reference,
            "; more may exist (other-modules, interface-tables)",
            "\"open\": [\"other-modules\", \"interface-tables\"]",
        ),
        (
            object,
            "; more may exist (other-modules)",
            "\"open\": [\"other-modules\"]",
        ),
    ] {
        let seen = written(&file, &[site], false);
        assert!(seen.contains(text), "{text} in {seen}");
        let seen = written(&file, &[site], true);
        assert!(seen.contains(json), "{json} in {seen}");
    }
}

/// The JSON says what each origin of a mixed register supposes.
#[test]
fn every_origin_of_a_mixed_register_has_its_assumptions() {
    let mut app = App::new();
    // push ebx; mov ebx, eax; the call; test ecx, ecx; je over mov edx, [ebx]
    let (_, site) = app.function(&[
        Bytes(&[0x53, 0x8b, 0xd8]),
        UNKNOWN_CALL,
        Bytes(&[0x85, 0xc9, 0x74, 2, 0x8b, 0x13]),
        BY_EDX,
        Bytes(&[0x5b]),
        RET,
    ]);
    let file = app.package.build();
    assert_eq!(one(&[&file], site, &VcallOptions::default()).form, "mixed");
    let json = written(&file, &[site], true);
    let origin = "{\"kind\": null, \"type\": null, \"exact\": false, \"assumptions\": ";
    assert_eq!(json.matches(origin).count(), 2, "{json}");
    assert_eq!(
        json.matches(&format!("{origin}[\"abi-assumed\"]")).count(),
        1,
        "{json}"
    );
}

/// A register may have what an instruction left in another one.
#[test]
fn a_step_names_the_register_that_its_instruction_wrote() {
    let mut app = App::new();
    // push ecx; mov eax, esp; mov edx, [eax]
    let (start, site) = app.function(&[
        Bytes(&[0x51, 0x8b, 0xc4]),
        TABLE,
        BY_EDX,
        Bytes(&[0x59]),
        RET,
    ]);
    let file = app.package.build();
    let text = written(&file, &[site], false);
    let step = format!("      eax is the esp that push ecx at 0x{start:08x} left\n");
    assert!(text.contains(&step), "{step} in {text}");
}

/// An address that is no call keeps its error when the quota ends before it,
/// and is not one of the sites that the quota left.
#[test]
fn a_quota_does_not_change_the_error_of_a_site() {
    let mut app = App::new();
    let (start, site) = app.function(&[TABLE, BY_EDX, RET]);
    // The quota ends at the call, in a lot before that of this address.
    app.function(&[RET]);
    let vmt = app.package.class(Class {
        name: b"TLast",
        methods: &app.methods[..2],
        ..Class::default()
    });
    let file = app.package.build();
    let sites = [start, site, 0x10, vmt.vmt, app.leaf.vmt];
    let whole = ask(&[&file], &sites, &VcallOptions::default()).answers;
    let options = VcallOptions {
        session_limits: Some(CfgLimits {
            session_work: 0,
            ..CfgLimits::default()
        }),
        ..VcallOptions::default()
    };
    // In the lot that the quota ends, and in the ones after it.
    for lot in [1, FUNCTION_LOT] {
        let run = ask(&[&file], &sites, &VcallOptions { lot, ..options });
        assert_eq!(run.report.incomplete.sites, 1);
        for (at, (answer, whole)) in run.answers.iter().zip(&whole).enumerate() {
            match answer {
                Ok(seen) => assert_eq!((at, seen.level), (1, "incomplete")),
                Err(_) => assert_eq!(answer, whole),
            }
        }
    }
    // A run whose budget ends before the first table is read says so too.
    let mut budget = Budget::default();
    let image = PeView::parse(&file, &mut budget).unwrap();
    let sites = sites[..3].iter().map(|&site| Va(site.into()));
    let sites: Vec<_> = sites.collect();
    for limits in [
        crate::Limits {
            work: 0,
            ..budget.limits()
        },
        crate::Limits {
            memory_bytes: 0,
            ..budget.limits()
        },
    ] {
        let mut out = Vec::new();
        let options = VcallOptions::default();
        let report = run_vcall(
            &mut out,
            &[&image],
            &sites,
            &options,
            &mut Budget::new(limits),
        );
        assert_eq!(report.unwrap().incomplete.sites, 1);
        let text = String::from_utf8(out).unwrap();
        let lines: Vec<_> = text.lines().filter(|line| line.starts_with("0x")).collect();
        assert!(lines[0].contains(": not an indirect call through a register: "));
        assert!(lines[1].ends_with(" call dword ptr [edx + 4]"), "{text}");
        assert_eq!(lines[2], "0x00000010: not in the code of the file");
    }
    // The section of the code starts after the end of the file, so no address has a byte.
    let mut unbacked = file.clone();
    let header = unbacked.windows(5).position(|name| name == b".text");
    put32(&mut unbacked, header.unwrap() + 20, 0xff00_0400);
    let image = PeView::parse(&unbacked, &mut budget).unwrap();
    for work in [0, budget.limits().work] {
        let mut out = Vec::new();
        let limits = crate::Limits {
            work,
            ..budget.limits()
        };
        let budget = &mut Budget::new(limits);
        let options = VcallOptions::default();
        run_vcall(&mut out, &[&image], &sites, &options, budget).unwrap();
        let text = String::from_utf8(out).unwrap();
        let lines: Vec<_> = text.lines().filter(|line| line.starts_with("0x")).collect();
        let expected =
            [start, site, 0x10].map(|va| format!("{va:#010x}: not in the code of the file"));
        assert_eq!(lines, expected, "{work}");
    }
}

/// The bytes that a run for `sites` writes, those paid for and the sites left.
fn priced(file: &[u8], sites: &[u32], json: bool, work: u64) -> (u64, u64, u64) {
    let mut free = Budget::default();
    let image = PeView::parse(file, &mut free).unwrap();
    let sites: Vec<_> = sites.iter().map(|&site| Va(site.into())).collect();
    let mut budget = Budget::new(crate::Limits {
        work,
        ..free.limits()
    });
    let options = VcallOptions::default();
    solve(
        &[&image],
        &sites,
        &options,
        &mut budget,
        |report, solved, places| {
            let mut out = Vec::new();
            write::write(&mut out, solved, places, json)?;
            Ok((out.len() as u64, solved.paid(), report.incomplete.sites))
        },
    )
    .unwrap()
}

/// The price of an answer is what it takes in the longer format, with what its
/// lists decide and the names of the modules not given.
#[test]
fn an_answer_is_paid_for_by_the_byte() {
    let (long, mut cases) = wordy();
    let mut app = App::new();
    // The rows of the text are the longer ones at these addresses.
    for _ in 0..400 {
        let method = app.package.method();
        app.package.class(Class {
            name: b"T",
            parent: app.base.cell,
            methods: &[method, method],
            ..Class::default()
        });
    }
    app.package
        .import(&format!("{}.bpl", "y".repeat(900)), "@Unit@Name$qqrv");
    let (_, reference) = app.function(&[Site(&[0xff, 0x50, 4]), RET]);
    let short = app.package.build();
    let mut longer = [false; 2];
    let cases = cases.drain(..).map(|site| (&long, site));
    for (file, site) in cases.chain([(&short, reference)]) {
        const COPIES: u64 = 20;
        let work = Budget::default().limits().work;
        let sites = [site; COPIES as usize];
        let (text, paid, _) = priced(file, &sites, false, work);
        let (json, same, _) = priced(file, &sites, true, work);
        assert_eq!(paid, same);
        let most = text.max(json);
        longer[usize::from(json > text)] = true;
        // The brackets of the JSON and the last line of the text are not of
        // any answer.
        // A closed list does not name the module, of 200 bytes, that it pays for.
        // The order of the text takes 4 units or fewer for each of its rows.
        assert!(
            (most..most + COPIES * (800 + 4 * 402)).contains(&(paid + 64)),
            "{paid} for {text} and {json}"
        );
        // Knowing the price takes as much again, once.
        let (out, work, _) = spent(&[file], &[site], true, Budget::default().limits());
        assert!(work >= 2 * out.len() as u64, "{work} for {}", out.len());
    }
    assert_eq!(longer, [true; 2]);
}

/// Once the quota ends, an answer has nothing that was not paid for.
#[test]
fn an_unpaid_answer_does_not_show_its_steps() {
    let mut app = App::new();
    let method = app.methods[1];
    app.package
        .export(&format!("@App@{}$qqrv", "x".repeat(4000)), method);
    // call method; mov edx, eax; xor eax, eax
    let code = [Call(method), Bytes(&[0x8b, 0xd0, 0x33, 0xc0]), BY_EDX, RET];
    let sites = [(); 10].map(|()| app.function(&code).1);
    let file = app.package.build();
    for json in [false, true] {
        let most = Budget::default().limits().work;
        let needed = most - {
            let (mut low, mut high) = (0, most);
            while high - low > 1 {
                let work = (low + high) / 2;
                match priced(&file, &sites, json, work).2 {
                    0 => high = work,
                    _ => low = work,
                }
            }
            most - high
        };
        let mut seen = std::collections::BTreeSet::new();
        for less in 0..60 {
            let work = needed.saturating_sub(1 + less * 1000);
            let (out, paid, left) = priced(&file, &sites, json, work);
            assert!(
                out <= paid + left * 512 + 64,
                "{out} for {paid}, {left} left"
            );
            seen.insert(left);
        }
        assert!(seen.len() > 5, "{seen:?}");
    }
}

/// A quota that ends in the lists takes those of every class before the one of
/// a class.
#[test]
fn a_quota_that_ends_in_the_lists_keeps_what_says_more() {
    /// Enough text for the lists to take more than what is reserved before
    /// the flows.
    const COPIES: usize = 1000;
    let mut app = App::new();
    let method = app.package.method();
    for _ in 0..40 {
        app.package.class(Class {
            name: b"T",
            parent: app.base.cell,
            methods: &[method, method],
            ..Class::default()
        });
    }
    let (_, any) = app.function(&[Site(&[0xff, 0x50, 4]), RET]);
    let load = Address(0xba, app.leaf.vmt);
    let (_, known) = app.function(&[load, BY_EDX, RET]);
    let file = app.package.build();
    let mut free = Budget::default();
    let image = PeView::parse(&file, &mut free).unwrap();
    let mut sites = vec![Va(any.into()); COPIES];
    sites.push(Va(known.into()));
    let left = |work| {
        let mut budget = Budget::new(crate::Limits {
            work,
            ..free.limits()
        });
        let options = VcallOptions::default();
        solve(&[&image], &sites, &options, &mut budget, |_, solved, at| {
            Ok([0, COPIES].map(|site| solved.place(at[site]).stopped().is_some()))
        })
        .unwrap()
    };
    let (mut low, mut high) = (0, free.limits().work);
    assert_eq!(left(high), [false; 2]);
    while high - low > 1 {
        let work = (low + high) / 2;
        match left(work) {
            [false, false] => high = work,
            _ => low = work,
        }
    }
    assert_eq!(left(low), [true, false]);
    // Whatever the quota, the one with the class is never lost alone.
    let ends: Vec<_> = (0..40).map(|step| left(high * step / 40)).collect();
    assert!(!ends.contains(&[false, true]), "{ends:?}");
}

/// A function may spend a quota of its own before the one of the session ends
/// the rest.
#[test]
fn two_quotas_of_one_run_are_counted_apart() {
    let mut app = App::new();
    // test ecx, ecx; je to the next one
    let branches = [0x85, 0xc9, 0x74, 0].repeat(300);
    let large = app.function(&[TABLE, Bytes(&branches), BY_EDX, RET]).1;
    // The bytes after them make the others wait for the large one.
    let after = [0xcc; 4000];
    let small = [(); 20].map(|()| app.function(&[TABLE, BY_EDX, RET, Bytes(&after)]).1);
    let file = app.package.build();
    let sites = [&[large][..], &small].concat();
    let mut apart = false;
    for step in 0..400 {
        let options = VcallOptions {
            lot: 1,
            session_limits: Some(CfgLimits {
                flow_work: 2000,
                session_work: step * 100,
                ..CfgLimits::default()
            }),
            ..VcallOptions::default()
        };
        let report = ask(&[&file], &sites, &options).report;
        let counts: u64 = report
            .incomplete
            .quotas
            .iter()
            .map(|&(_, sites)| sites)
            .sum();
        assert_eq!(counts, report.incomplete.sites);
        if let [(one, 1), (other, more)] = report.incomplete.quotas[..] {
            assert!(one != other && more > 1);
            apart = true;
        }
    }
    assert!(apart);
}

/// The quota may end while the sites are put in lots.
#[test]
fn a_quota_that_ends_before_the_lots_is_no_error() {
    let mut app = App::new();
    let (_, site) = app.function(&[TABLE, BY_EDX, RET]);
    let file = app.package.build();
    // Addresses outside the image are sorted and put in lots too.
    let sites: Vec<_> = (0..3000).chain([site]).collect();
    let mut ends = [0; 2];
    for step in 0..300 {
        ends[priced(&file, &sites, false, step * 1000).2 as usize] += 1;
    }
    assert!(ends[1] > 100, "{ends:?}");
}

/// The first classes of an address are those of its first rows.
#[test]
fn the_text_names_the_first_classes_in_their_order() {
    let mut app = App::new();
    let method = app.package.method();
    let classes = [b"TE", b"TD", b"TC", b"TB"].map(|name| {
        app.package.class(Class {
            name,
            parent: app.base.cell,
            methods: &[method, method],
            ..Class::default()
        })
    });
    let (_, site) = app.function(&[Site(&[0xff, 0x50, 4]), RET]);
    let file = app.package.build();
    let shown = [("TB", 3), ("TC", 2), ("TD", 1)]
        .map(|(name, at)| format!("{name} at 0x{:08x} (VMT)", classes[at].vmt));
    let line = format!(
        "      0x{method:08x} app.bpl, 4 classes: {} and 1 more\n",
        shown.join(", ")
    );
    let text = written(&file, &[site], false);
    assert!(text.contains(&line), "{line} in {text}");
}

/// Putting the rows of a list in the order of the text takes memory too.
#[test]
fn the_order_of_the_rows_has_its_memory() {
    const CLASSES: usize = 1024;
    let mut app = App::new();
    for _ in 2..CLASSES {
        app.package.class(Class {
            name: b"T",
            parent: app.base.cell,
            methods: &app.methods[..2],
            ..Class::default()
        });
    }
    let (_, listed) = app.function(&[Site(&[0xff, 0x50, 4]), RET]);
    let (_, empty) = app.function(&[Site(&[0xff, 0x50, 0x40]), RET]);
    let file = app.package.build();
    let memory = |site| spent(&[&file], &[site], false, Budget::default().limits()).2;
    // A list that grows by doubling is paid for at each size, from 4 on.
    let grown = 2 * CLASSES - 4;
    let kept = grown * (size_of::<lists::Row<'_, '_>>() + size_of::<crate::slots::SlotTarget>());
    // The rows are put in one order to join the equal ones, which takes half
    // of them more, and in another for the text.
    let half = CLASSES / 2 * size_of::<lists::Row<'_, '_>>();
    let sorting = half as u64 + write::sorting_memory(CLASSES);
    let more = memory(listed) - memory(empty);
    assert!(
        more.abs_diff(kept as u64 + sorting) < 1024,
        "{more} for {kept} and {sorting}"
    );
}

/// The memory held to put the rows in order is the one of the widest list, also
/// when the lists grow by one row at a time.
#[test]
fn the_order_of_lists_that_grow_a_row_at_a_time_has_its_memory() {
    const LISTS: usize = 30;
    const NARROWEST: usize = 5;
    const WIDEST: usize = NARROWEST + LISTS - 1;
    // One list for each slot, read in the order of the slots. The two images
    // have the same rows, in lists that grow in one and that shrink in the
    // other.
    let memory = |growing: bool| {
        let mut package = Package::new("app.bpl");
        let method = package.method();
        let root = package.class(Class {
            name: b"TObject",
            ..Class::default()
        });
        for class in 0..WIDEST {
            let slots: [u32; LISTS] = std::array::from_fn(|slot| {
                let rows = if growing {
                    NARROWEST + slot
                } else {
                    WIDEST - slot
                };
                if class < rows { method } else { 0 }
            });
            package.class(Class {
                name: b"T",
                parent: root.cell,
                methods: &slots,
                ..Class::default()
            });
        }
        let sites: [u32; LISTS] = std::array::from_fn(|slot| {
            let call = [0xff, 0x52, 4 * slot as u8];
            let (start, site) = put(&mut package, &[TABLE, Site(&call), RET]);
            package.export(&format!("@App@F{start:x}$qqrv"), start);
            site
        });
        let file = package.build();
        let text = written(&file, &sites, false);
        for rows in [NARROWEST, WIDEST] {
            assert!(
                text.contains(&format!("{rows} classes")),
                "{rows} in {text}"
            );
        }
        spent(&[&file], &sites, false, Budget::default().limits()).2
    };
    assert_eq!(memory(true), memory(false));
}

/// The rows of the tables that the code loads are put in order too.
#[test]
fn the_order_of_the_known_rows_has_its_memory() {
    let file = App::new().package.build();
    let mut budget = Budget::default();
    let image = PeView::parse(&file, &mut budget).unwrap();
    let views = [&image];
    let set = ImageSet::build(&views, &mut budget).unwrap();
    let classes = ClassWorld::build(&set, &mut budget).unwrap();
    let interfaces = Interfaces::default();
    let moves = lists::Moves::new(&set);
    let before = budget.used().memory_bytes;
    lists::read(
        &classes,
        None,
        &interfaces,
        &Trace::default(),
        &[],
        Assumptions::ALL,
        &moves,
        &mut budget,
    )
    .unwrap();
    // The name of the only module, its place among all, in two lists, and the
    // rows, one for each definition.
    let name = (size_of::<Option<&[u8]>>() + 2 * size_of::<u32>()) as u64;
    let sorting = write::sorting_memory(DEFINITIONS);
    assert_eq!(budget.used().memory_bytes - before, name + sorting);
}

/// The table is read once, and each address after that pays for its search.
#[test]
fn the_search_of_a_relocation_is_paid_for() {
    let mut app = App::new();
    let load = Address(0xba, app.leaf.vmt);
    let (start, _) = app.function(&[load, RET]);
    let file = app.package.build();
    let mut budget = Budget::default();
    let image = PeView::parse(&file, &mut budget).unwrap();
    let mut entries = 0;
    Relocations::scan_highlow(&image, &mut budget, |_, _| {
        entries += 1;
        Ok(())
    })
    .unwrap();
    let mut analysis = Analysis::new(&image, &mut budget);
    let at = Va(u64::from(start) + 1);
    let mut spent = [(); 2].map(|()| {
        let before = analysis.budget().used().work;
        assert_eq!(analysis.follows_image(at).unwrap(), Ok(true));
        analysis.budget().used().work - before
    });
    let search = search_work(entries);
    assert_eq!(spent[1], search);
    spent[0] -= search;
    assert!(spent[0] >= entries as u64, "{spent:?} for {entries}");
}

/// A byte that no output shows as it is takes four, and a name is paid for as
/// it is read and as it is shown, before anything is written.
#[test]
fn a_name_is_paid_for_before_it_is_written() {
    let name = "@App@T\u{e9}\u{e9}@Draw$qqrv";
    let (read, shown) = (name.len() as u64, name.len() as u64 + 3 * 4);
    let mut app = App::new();
    app.package.export(name, app.methods[0]);
    let file = app.package.build();
    let target = Va(app.methods[0].into());
    let text = |work: u64| {
        let mut budget = Budget::default();
        let view = PeView::parse(&file, &mut budget).unwrap();
        let limits = budget.limits();
        let mut budget = Budget::new(crate::Limits { work, ..limits });
        let mut analysis = Analysis::new(&view, &mut budget);
        let plain = analysis.call_target_name(target).map(|name| name.is_some());
        let found = plain.is_ok_and(|named| named);
        let before = analysis.budget().used().work;
        let _ = analysis.call_target_name(target).map(drop);
        let search = analysis.budget().used().work - before;
        let before = analysis.budget().used().work;
        let text = analysis.call_target_text(target);
        let used = analysis.budget().used().work;
        (found, text.ok().flatten(), used - before - search, used)
    };
    let (found, whole, paid, used) = text(1 << 40);
    assert!(found);
    assert_eq!(whole.unwrap().len() as u64, shown);
    assert_eq!(paid, read + shown);
    assert!(text(used).1.is_some());
    assert!(text(used - 1).1.is_none());

    let name = name.as_bytes();
    let declared = |record, name, work: u64| {
        let limits = Budget::default().limits();
        let mut budget = Budget::new(crate::Limits { work, ..limits });
        let text = trace::declared(record, name, usize::MAX, &mut budget);
        (text.ok(), budget.used().work)
    };
    for (record, by_name, names) in [
        (None, Some(name), 1),
        (Some((name, name)), None, 2),
        (Some((name, name)), Some(name), 3),
    ] {
        let (text, paid) = declared(record, by_name, 1 << 40);
        assert_eq!(paid, 64 + names * (read + shown));
        assert!(text.unwrap().len() as u64 <= 64 + names * shown);
        assert!(declared(record, by_name, paid).0.is_some());
        assert!(declared(record, by_name, paid - 1).0.is_none());
    }
}

/// The rows of one method compare the names of their classes, by the byte.
#[test]
fn the_names_of_the_classes_are_compared_for_what_was_paid() {
    const CLASSES: usize = 64;
    let work = |length: usize, reversed: bool| {
        let mut app = App::new();
        for at in 0..CLASSES {
            let last = if reversed { CLASSES - at } else { at };
            let name = format!("{}{last:03}", "x".repeat(length - 3));
            app.package.class(Class {
                name: name.as_bytes(),
                parent: app.base.cell,
                methods: &app.methods[..2],
                ..Class::default()
            });
        }
        let (_, site) = app.function(&[Site(&[0xff, 0x50, 4]), RET]);
        let file = app.package.build();
        spent(&[&file], &[site], false, Budget::default().limits()).1
    };
    // The classes with short names are compared for the same in both.
    let more = |length| work(length, true) - work(length, false);
    let [first, second, third] = [50, 150, 250].map(more);
    assert_eq!(second - first, third - second);
    assert_eq!((second - first) % 100, 0);
    assert!(
        (second - first) / 100 > CLASSES as u64 / 2,
        "{first} {second}"
    );
}

/// The names of the modules are compared once and by the byte, and each image
/// has the place of its name.
#[test]
fn the_names_of_the_modules_are_compared_for_what_was_paid() {
    let read = |names: &[&str]| {
        let files = names.iter().zip(1..).map(|(name, methods)| {
            // Two equal files would be one image.
            let mut package = Package::new(name);
            for _ in 0..methods {
                package.method();
            }
            package.build()
        });
        let files: Vec<_> = files.collect();
        let mut free = Budget::default();
        let images = files.iter().map(|file| PeView::parse(file, &mut free));
        let images: Vec<_> = images.map(Result::unwrap).collect();
        let views: Vec<_> = images.iter().collect();
        let mut budget = Budget::default();
        let set = ImageSet::build(&views, &mut budget).unwrap();
        let classes = ClassWorld::build(&set, &mut budget).unwrap();
        let interfaces = Interfaces::default();
        let moves = lists::Moves::new(&set);
        let before = budget.used().work;
        let (traced, accepted) = (Trace::default(), Assumptions::ALL);
        let lists = lists::read(
            &classes,
            None,
            &interfaces,
            &traced,
            &[],
            accepted,
            &moves,
            &mut budget,
        )
        .unwrap();
        let ranks: Vec<_> = (0..names.len()).map(|image| lists.rank(image)).collect();
        (ranks, budget.used().work - before)
    };
    assert_eq!(read(&["b.bpl", "a.bpl", "b.bpl", "c.bpl"]).0, [1, 0, 1, 2]);
    let [short, long] = [40, 4000].map(|length| {
        let name = "x".repeat(length);
        read(&[&format!("{name}b"), &format!("{name}a")]).1
    });
    // Twice to sort the two and once to tell them apart.
    assert_eq!(long - short, 3 * 3960);
}

/// The names of the modules that were not given are compared by the byte too.
#[test]
fn the_names_of_the_modules_not_given_are_compared_for_what_was_paid() {
    let work = |length: usize| {
        let mut app = App::new();
        let name = "x".repeat(length);
        for last in ["B", "a", "A"] {
            app.package
                .import(&format!("{name}{last}"), "@Unit@Name$qqrv");
        }
        let file = app.package.build();
        let mut budget = Budget::default();
        let image = PeView::parse(&file, &mut budget).unwrap();
        let views = [&image];
        let set = ImageSet::build(&views, &mut budget).unwrap();
        let classes = ClassWorld::build(&set, &mut budget).unwrap();
        let interfaces = Interfaces::default();
        let moves = lists::Moves::new(&set);
        let before = budget.used().work;
        let (traced, accepted) = (Trace::default(), Assumptions::ALL);
        let lists = lists::read(
            &classes,
            None,
            &interfaces,
            &traced,
            &[],
            accepted,
            &moves,
            &mut budget,
        )
        .unwrap();
        assert_eq!(lists.missing.len(), 2);
        budget.used().work - before
    };
    // Four comparisons sort them, another pass reads each one, and the two that
    // are left are written in an answer.
    assert_eq!(work(1040) - work(40), (4 + 3 + 2) * 1000);
}

/// What reading and paying for the lists of a query costs, to the unit, so that
/// nothing of it is read or kept without its charge.
#[cfg(target_pointer_width = "64")]
#[test]
fn the_costs_of_the_lists_of_a_query() {
    let (file, sites) = wordy();
    let mut free = Budget::default();
    let image = PeView::parse(&file, &mut free).unwrap();
    let sites: Vec<_> = sites.iter().map(|&site| Va(site.into())).collect();
    let options = VcallOptions::default();
    solve(
        &[&image],
        &sites,
        &options,
        &mut free,
        |_, solved, places| {
            let traced = solved.place(places[0]).traced;
            let sites: Vec<_> = (0..traced.sites.len()).collect();
            let mut budget = Budget::default();
            let views = [&image];
            let set = ImageSet::build(&views, &mut budget)?;
            let classes = ClassWorld::build(&set, &mut budget)?;
            let interfaces = Interfaces::default();
            let moves = lists::Moves::new(&set);
            let before = budget.used();
            let read = lists::read(
                &classes,
                None,
                &interfaces,
                traced,
                &sites,
                options.accepted,
                &moves,
                &mut budget,
            )?;
            assert!(read.stop().is_none());
            let used = budget.used();
            let spent = [
                used.work - before.work,
                used.memory_bytes - before.memory_bytes,
            ];
            assert_eq!(spent, [759_527, 48_137]);
            Ok(())
        },
    )
    .unwrap();
}

/// The searches that pass the starts that only a call gives are paid, however few the others are.
#[test]
fn the_order_of_the_sites_pays_for_the_starts_that_it_passes() {
    const CALLED: usize = 600;
    let mut package = Package::new("Called.bpl");
    // Text, then push ebp; mov ebp, esp; pop ebp; ret.
    let starts: Vec<u32> = (0..CALLED)
        .map(|_| {
            package.align();
            package.put(b"\x03ABC\x55\x8b\xec\x5d\xc3") + 4
        })
        .collect();
    let caller = package.put(&[0xc3, 0x90]) + 2;
    package.put(&[0x55, 0x8b, 0xec]);
    for start in starts {
        let next = package.here() + 5;
        package.put(&[0xe8]);
        package.put(&start.wrapping_sub(next).to_le_bytes());
    }
    package.put(&[0x5d, 0xc3]);
    package.export("@Unit@Caller$qqrv", caller);
    let file = package.build();
    let mut budget = Budget::default();
    let image = PeView::parse(&file, &mut budget).unwrap();
    let mut analysis = Analysis::new(&image, &mut budget);
    let index = analysis.code_index().unwrap();
    assert!(index.starts().len() - index.bounded_len() >= CALLED);
    let sites: Vec<Va> = (0..64).map(|at| Va(u64::from(caller) + at)).collect();
    let mut order = Budget::default();
    order.sort(sites.len()).unwrap();
    let before = analysis.budget().used().work;
    crate::LOOKED.set(0);
    trace::order_sites(&mut analysis, &sites).unwrap();
    let paid = analysis.budget().used().work - before - order.used().work;
    // Those of the sort are in what it pays.
    let looked = crate::LOOKED.get().saturating_sub(order.used().work);
    assert!(looked <= paid, "{looked} {paid}");
}

/// The classes of one address come by the name of their module before their own.
#[test]
fn the_classes_of_one_address_come_by_module_and_then_by_name() {
    let made = [("b.bpl", b"TA"), ("a.bpl", b"TB")].map(|(module, name)| {
        let mut package = Package::new(module);
        let method = package.method();
        package.class(Class {
            name,
            methods: &[method],
            ..Class::default()
        });
        let (_, site) = put(&mut package, &[TABLE, Site(&[0xff, 0x12]), RET]);
        package.export("@Unit@Run$qqrv", site - 2);
        (package.build(), site, method)
    });
    let [(first, site, method), (second, _, same)] = &made;
    assert_eq!(method, same);
    let seen = one(&[first, second], *site, &VcallOptions::default());
    let images: Vec<_> = seen.rows.iter().map(|row| row.0).collect();
    assert_eq!(images, [1, 0]);
}

/// Writing the text compares no more than what the price of its lists has for
/// it, and the parts of a site pay for the sorts of all its rows.
#[test]
fn the_order_of_the_text_takes_no_more_than_what_was_paid() {
    const CLASSES: usize = 700;
    let mut app = App::new();
    // The text is the longer format when most methods are of one class.
    for at in 0..CLASSES {
        let own = app.package.method();
        let method = if at % 20 == 0 { app.methods[1] } else { own };
        app.package.class(Class {
            name: b"T",
            parent: app.base.cell,
            methods: &[method, method],
            ..Class::default()
        });
    }
    let (_, site) = app.function(&[Site(&[0xff, 0x50, 4]), RET]);
    let file = app.package.build();
    let mut budget = Budget::default();
    let image = PeView::parse(&file, &mut budget).unwrap();
    let options = VcallOptions::default();
    let sites = [Va(site.into())];
    solve(
        &[&image],
        &sites,
        &options,
        &mut budget,
        |_, solved, places| {
            crate::LOOKED.set(0);
            write::write(&mut Vec::new(), solved, places, false)?;
            let looked = crate::LOOKED.get();
            let rows = CLASSES as u64 + 2;
            assert!(looked >= rows - 1, "{looked}");
            // The price of the text has it, with three passes more.
            let place = solved.place(places[0]);
            let facts = place.traced.sites[place.at].1.facts.as_ref().unwrap();
            let answer = Answer::of(&place, facts);
            let [list] = &answer.lists[..] else {
                panic!("one list")
            };
            assert_eq!(list.classes as u64, rows);
            let mut free = Budget::default();
            let mut price = |most| write::list_price(place.lists, list, most, &mut free);
            let (alone, paired) = (price(0)?.0, price(2 * rows as usize)?.0);
            let bound = write::order_work(rows as usize, 2 * rows as usize);
            assert_eq!(paired - alone, bound - looked - 3 * rows);
            Ok(())
        },
    )
    .unwrap();

    // The most comparisons of one sort, which joins two halves with one for
    // each item.
    fn sort(rows: usize) -> u64 {
        match rows {
            0 | 1 => 0,
            _ => sort(rows / 2) + sort(rows - rows / 2) + rows as u64,
        }
    }
    let mut seed = 7usize;
    for _ in 0..20_000 {
        let mut random = |below: usize| {
            seed = (seed * 1_664_525 + 1_013_904_223) & 0xffff_ffff;
            (seed >> 8) % below
        };
        let lists = 1 + random(17);
        let scale = 1 << random(12);
        let parts: Vec<_> = (0..lists).map(|_| random(scale) + 1).collect();
        let all: usize = parts.iter().sum();
        let paid = parts
            .iter()
            .map(|&rows| write::order_work(rows, rows * lists));
        assert!(
            paid.sum::<u64>() >= 4 * (sort(all) + all as u64),
            "{parts:?}"
        );
    }
}
