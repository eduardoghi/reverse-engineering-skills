#![forbid(unsafe_code)]

//! Fingerprints over generated images: the canonical text, its invariance
//! and sensitivity, the trust policy and the depth evaluation against an
//! oracle without memoization.

use std::collections::BTreeMap;

use bpl_xref::analysis::Analysis;
use bpl_xref::cfg::{CfgLimits, CfgResource};
use bpl_xref::fingerprint::{self, Cause, Fingerprint, Fingerprinter, Partial};
use bpl_xref::{Budget, Limits, PeView, Va};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

const DOMAIN: &str = "bpl-xref fingerprint v2";

fn va(rva: u32) -> u64 {
    BASE + u64::from(rva)
}

fn rel32(from: u32, length: u32, to: u32) -> [u8; 4] {
    to.wrapping_sub(from + length).to_le_bytes()
}

/// Bytes of a function at `rva`, written instruction by instruction.
struct Function {
    rva: u32,
    bytes: Vec<u8>,
}

impl Function {
    fn new(rva: u32) -> Self {
        Self {
            rva,
            bytes: vec![0x55, 0x8b, 0xec],
        }
    }

    fn pc(&self) -> u32 {
        self.rva + self.bytes.len() as u32
    }

    fn raw(&mut self, bytes: &[u8]) -> &mut Self {
        self.bytes.extend_from_slice(bytes);
        self
    }

    fn call(&mut self, target: u32) -> &mut Self {
        let rel = rel32(self.pc(), 5, target);
        self.raw(&[0xe8]).raw(&rel)
    }

    fn with_abs(&mut self, opcode: &[u8], target: u64) -> &mut Self {
        self.raw(opcode).raw(&(target as u32).to_le_bytes())
    }

    fn end(&mut self) -> &mut Self {
        self.raw(&[0x5d, 0xc3])
    }

    fn put(&self, pe: &mut Pe) {
        pe.code(self.rva, &self.bytes);
    }
}

/// An AnsiString literal at `rva` of the data section; returns its address.
fn literal(pe: &mut Pe, rva: u32, text: &str) -> u64 {
    literal_at(pe, BASE, rva, text)
}

/// [`literal`] in an image loaded at `base`.
fn literal_at(pe: &mut Pe, base: u64, rva: u32, text: &str) -> u64 {
    let at = (rva - DATA_RVA) as usize;
    pe.data[at..at + 4].copy_from_slice(&[0xff; 4]);
    pe.data[at + 4..at + 8].copy_from_slice(&(text.len() as u32).to_le_bytes());
    pe.data[at + 8..at + 8 + text.len()].copy_from_slice(text.as_bytes());
    pe.data[at + 8 + text.len()] = 0;
    base + u64::from(rva + 8)
}

fn budget() -> Budget {
    Budget::new(Limits {
        memory_bytes: 256 << 20,
        work: 512 << 20,
        ..Limits::default()
    })
}

/// The result and the canonical lines of each of `starts`, from one
/// fingerprinter.
fn lines_of(file: &[u8], depth: u32, starts: &[u32]) -> Vec<(Fingerprint, Vec<String>)> {
    lines_at(file, BASE, depth, starts)
}

/// [`lines_of`] for an image loaded at `base`.
fn lines_at(file: &[u8], base: u64, depth: u32, starts: &[u32]) -> Vec<(Fingerprint, Vec<String>)> {
    let mut budget = budget();
    let image = PeView::parse(file, &mut budget).unwrap();
    let mut analysis = Analysis::new(&image, &mut budget);
    let mut fingerprinter = Fingerprinter::new(depth);
    starts
        .iter()
        .map(|&rva| {
            let mut lines = Vec::new();
            let result = fingerprinter
                .lines(&mut analysis, Va(base + u64::from(rva)), |_, line| {
                    lines.push(line.to_owned())
                })
                .unwrap();
            (result, lines)
        })
        .collect()
}

fn digest_of(file: &[u8], depth: u32, rva: u32) -> Fingerprint {
    let mut budget = budget();
    let image = PeView::parse(file, &mut budget).unwrap();
    let mut analysis = Analysis::new(&image, &mut budget);
    Fingerprinter::new(depth)
        .fingerprint(&mut analysis, Va(va(rva)))
        .unwrap()
}

type Change = fn(&mut Pe, &mut Function, &Layout);

fn digest(result: Fingerprint) -> [u8; 32] {
    match result {
        Fingerprint::Digest(digest) => digest,
        other => panic!("no digest: {other:?}"),
    }
}

/// A function that touches an import, an export, a literal, a data address,
/// an internal branch, a value outside the image and a byte table.
fn sample(shift: u32, mutate: impl FnOnce(&mut Pe, &mut Function, &Layout)) -> (Vec<u8>, u32) {
    sample_at(BASE, shift, mutate)
}

/// [`sample`] in an image whose `ImageBase` is `base`.
fn sample_at(
    base: u64,
    shift: u32,
    mutate: impl FnOnce(&mut Pe, &mut Function, &Layout),
) -> (Vec<u8>, u32) {
    let mut pe = Pe::new();
    let layout = Layout {
        helper: 0x1040 + shift,
        named: 0x1060 + shift,
        literal: literal_at(&mut pe, base, 0x4400 + shift, "C:\\build\\src\\Unit1.pas"),
        other_literal: literal_at(&mut pe, base, 0x4440 + shift, "Other text"),
        data: base + u64::from(0x4600 + shift),
        slot: 0x4700 + shift,
    };
    pe.import = Some(("GetTickCount".to_owned(), layout.slot));
    pe.export("Named", layout.named);
    Function::new(layout.named).end().put(&mut pe);
    let start = 0x1100 + shift;
    pe.export("Sample", start);
    let mut function = Function::new(start);
    function
        .with_abs(&[0xa1], layout.data)
        .with_abs(&[0xb8], layout.literal)
        .with_abs(&[0xff, 0x15], base + u64::from(layout.slot))
        .call(layout.named)
        .raw(&[0x3d, 0x00, 0x00, 0x00, 0x10]);
    mutate(&mut pe, &mut function, &layout);
    // je over `add eax, ebx`, an internal branch.
    function.raw(&[0x74, 0x02, 0x01, 0xd8]);
    function.end().put(&mut pe);
    // An unnamed function after the sample, the callee of the depth tests.
    Function::new(layout.helper).end().put(&mut pe);
    let mut file = pe.build();
    put32(&mut file, OPTIONAL + 28, base as u32);
    (file, start)
}

struct Layout {
    helper: u32,
    named: u32,
    literal: u64,
    other_literal: u64,
    data: u64,
    slot: u32,
}

#[test]
fn the_canonical_text_names_what_each_address_stands_for() {
    let (file, start) = sample(0, |_, _, _| {});
    let [(result, lines)] = lines_of(&file, 0, &[start]).try_into().unwrap();
    assert_eq!(
        lines,
        [
            "push ebp",
            "mov ebp, esp",
            "mov eax, dword ptr [address]",
            "mov eax, 'Unit1.pas'",
            "call dword ptr [GetTickCount]",
            "call Named",
            "cmp eax, 0x10000000",
            "je +0x21",
            "add eax, ebx",
            "pop ebp",
            "ret ",
        ]
    );
    assert_eq!(result, Fingerprint::Digest(oracle_digest(&lines)));
}

#[test]
fn the_oracle_hash_is_sha_256() {
    // From Python's hashlib.
    assert_eq!(
        fingerprint::hex(&sha256(format!("{DOMAIN}\nret ").as_bytes())),
        "5ae9a361c6d0b441f02f1a166be3cc00b919a4217044049c00925cbfaa780d58"
    );
}

#[test]
fn moving_the_code_and_the_data_keeps_the_digest() {
    let (file, start) = sample(0, |_, _, _| {});
    let (moved, moved_start) = sample(0x200, |_, _, _| {});
    assert_eq!(
        digest(digest_of(&file, 0, start)),
        digest(digest_of(&moved, 0, moved_start))
    );
}

#[test]
fn changes_that_the_normalization_erases_keep_the_digest() {
    let (file, start) = sample(0, |_, _, _| {});
    let base = digest(digest_of(&file, 0, start));
    let erased: [(&str, Change, Change); 3] = [
        (
            "another data address",
            |_, f, l| {
                f.with_abs(&[0xa1], l.data);
            },
            |_, f, l| {
                f.with_abs(&[0xa1], l.data + 0x10);
            },
        ),
        (
            "the same source file in another folder and place",
            |_, f, l| {
                f.with_abs(&[0xb8], l.literal);
            },
            |pe, f, _| {
                let copy = literal(pe, 0x4500, "D:/other/folder/Unit1.pas");
                f.with_abs(&[0xb8], copy);
            },
        ),
        (
            "bytes of the data",
            |_, f, l| {
                f.with_abs(&[0xa1], l.data);
            },
            |pe, f, l| {
                pe.data[(l.data - va(DATA_RVA)) as usize] = 0x55;
                f.with_abs(&[0xa1], l.data);
            },
        ),
    ];
    for (name, reference, change) in erased {
        let (reference, reference_start) = sample(0, reference);
        let (changed, changed_start) = sample(0, change);
        assert_eq!(
            digest(digest_of(&reference, 0, reference_start)),
            digest(digest_of(&changed, 0, changed_start)),
            "{name}"
        );
    }
    assert_ne!(base, [0; 32]);
}

#[test]
fn semantically_relevant_changes_change_the_digest() {
    let (reference, start) = sample(0, |_, f, l| {
        f.raw(&[0x01, 0xc8])
            .call(l.named)
            .with_abs(&[0xb8], l.literal);
    });
    let reference = digest(digest_of(&reference, 0, start));
    let relevant: [(&str, Change); 4] = [
        ("mnemonic", |_, f, l| {
            f.raw(&[0x29, 0xc8])
                .call(l.named)
                .with_abs(&[0xb8], l.literal);
        }),
        ("operand", |_, f, l| {
            f.raw(&[0x01, 0xd0])
                .call(l.named)
                .with_abs(&[0xb8], l.literal);
        }),
        ("named target", |pe, f, l| {
            pe.export("Renamed", l.named + 0x10);
            Function::new(l.named + 0x10).end().put(pe);
            f.raw(&[0x01, 0xc8])
                .call(l.named + 0x10)
                .with_abs(&[0xb8], l.literal);
        }),
        ("referenced literal", |_, f, l| {
            f.raw(&[0x01, 0xc8])
                .call(l.named)
                .with_abs(&[0xb8], l.other_literal);
        }),
    ];
    for (name, change) in relevant {
        let (changed, changed_start) = sample(0, change);
        assert_ne!(
            reference,
            digest(digest_of(&changed, 0, changed_start)),
            "{name}"
        );
    }
}

#[test]
fn rebasing_the_image_keeps_the_digest() {
    let calls_helper: Change = |_, f, l| {
        f.call(l.helper);
    };
    let (file, start) = sample(0, calls_helper);
    // Above the `cmp eax, 0x10000000` of the sample, which would otherwise
    // fall inside the image and become `address`.
    for base in [0x80_0000, 0x2000_0000] {
        let (rebased, rebased_start) = sample_at(base, 0, calls_helper);
        assert_eq!(rebased_start, start);
        for depth in 0..3 {
            let [(result, lines)] = lines_of(&file, depth, &[start]).try_into().unwrap();
            let [(rebased_result, rebased_lines)] = lines_at(&rebased, base, depth, &[start])
                .try_into()
                .unwrap();
            assert_eq!(rebased_lines, lines, "{base:#x} {depth}");
            assert_eq!(digest(rebased_result), digest(result), "{base:#x} {depth}");
        }
    }
}

#[test]
fn changes_of_the_structure_change_the_digest() {
    // The sample ends with `je` over `add eax, ebx`, then `pop ebp; ret`.
    let (reference, start) = sample(0, |_, f, _| {
        f.raw(&[0x01, 0xc8, 0x29, 0xd0]);
    });
    let reference = digest(digest_of(&reference, 0, start));
    let structural: [(&str, Change); 4] = [
        ("an inserted instruction", |_, f, _| {
            f.raw(&[0x01, 0xc8, 0x90, 0x29, 0xd0]);
        }),
        ("a removed instruction", |_, f, _| {
            f.raw(&[0x01, 0xc8]);
        }),
        ("another internal branch target", |_, f, _| {
            // `jne` over the next instruction, one more block.
            f.raw(&[0x01, 0xc8, 0x75, 0x02, 0x29, 0xd0]);
        }),
        ("an unconditional branch over a block", |_, f, _| {
            // `jmp` over `sub eax, edx`, which leaves the flow.
            f.raw(&[0x01, 0xc8, 0xeb, 0x02, 0x29, 0xd0]);
        }),
    ];
    for (name, change) in structural {
        let (changed, changed_start) = sample(0, change);
        assert_ne!(
            reference,
            digest(digest_of(&changed, 0, changed_start)),
            "{name}"
        );
    }
}

/// A queried function that calls the unnamed function at `callee`, whose
/// body after the prologue is `body`.
fn caller_of(callee: u32, body: &[u8]) -> Vec<u8> {
    let mut pe = Pe::new();
    pe.export("Caller", FIRST);
    Function::new(FIRST).call(callee).end().put(&mut pe);
    Function::new(callee).raw(body).end().put(&mut pe);
    pe.build()
}

#[test]
fn the_body_of_an_unnamed_callee_counts_only_with_depth() {
    let zero = [0x31, 0xc0];
    let one = [0xb8, 0x01, 0x00, 0x00, 0x00];
    let reference = caller_of(0x1200, &zero);
    let cases = [
        ("another body", caller_of(0x1200, &one), false),
        ("another callee", caller_of(0x1300, &one), false),
        ("the same body elsewhere", caller_of(0x1300, &zero), true),
    ];
    for (name, changed, same) in cases {
        for depth in 0..3 {
            let before = digest(digest_of(&reference, depth, FIRST));
            let after = digest(digest_of(&changed, depth, FIRST));
            // Without depth the call is only `call address`.
            assert_eq!(before == after, same || depth == 0, "{name} {depth}");
        }
    }
}

/// A call to a thunk that jumps through an import takes the name of the import.
#[test]
fn a_call_to_an_import_thunk_names_the_import() {
    let (thunk, slot) = (0x1200, 0x4700);
    let mut pe = Pe::new();
    pe.import = Some(("GetTickCount".to_owned(), slot));
    pe.code(thunk, &[0xff, 0x25]);
    pe.pointer(thunk + 2, slot);
    pe.export("Caller", FIRST);
    Function::new(FIRST).call(thunk).end().put(&mut pe);
    let [(_, lines)] = lines_of(&pe.build(), 0, &[FIRST]).try_into().unwrap();
    assert_eq!(
        lines,
        [
            "push ebp",
            "mov ebp, esp",
            "call GetTickCount",
            "pop ebp",
            "ret ",
        ]
    );
}

/// The address where the code of a section ends is no code, so a call to it
/// has no callee for the depth.
#[test]
fn a_call_past_the_code_has_no_callee() {
    let size = 0x200;
    let end = TEXT_RVA + size;
    // The last byte of the code, the first one past it and the next.
    for (target, callee) in [(end - 1, true), (end, false), (end + 1, false)] {
        let mut pe = Pe::new();
        pe.text_virtual = size;
        pe.export("Caller", FIRST);
        Function::new(FIRST).call(target).end().put(&mut pe);
        pe.code(end - 1, &[0xc3]);
        let file = pe.build();
        let [flat, deep] = [0, 1].map(|depth| digest(digest_of(&file, depth, FIRST)));
        assert_eq!(flat != deep, callee, "{target:#x}");
    }
}

/// A call into the body of the function itself has no callee for the depth,
/// also to bytes that its flow does not reach.
#[test]
fn a_call_into_its_own_function_has_no_callee() {
    let mut pe = Pe::new();
    pe.export("Caller", FIRST);
    // jmp over `ff ff`, which decodes as no instruction, and a call to it.
    Function::new(FIRST)
        .raw(&[0xeb, 0x02, 0xff, 0xff])
        .call(FIRST + 5)
        .end()
        .put(&mut pe);
    let file = pe.build();
    let [flat, deep] = [0, 1].map(|depth| digest(digest_of(&file, depth, FIRST)));
    assert_eq!(deep, flat);
}

#[test]
fn an_address_that_starts_no_function_gets_the_python_reason() {
    let (file, start) = sample(0, |_, _, _| {});
    assert_eq!(digest_of(&file, 0, start + 1), Fingerprint::NotAStart);
}

#[test]
fn an_open_path_gives_a_partial_result_and_never_a_digest() {
    let mut pe = Pe::new();
    let start = 0x1100;
    Function::new(start).raw(&[0xff, 0xe0]).put(&mut pe);
    let file = pe.build();
    let result = digest_of(&file, 0, start);
    let Fingerprint::Partial(partial) = result else {
        panic!("{result:?}")
    };
    assert_eq!(partial.callee, None);
    assert!(matches!(partial.cause, Cause::Flow(_)), "{partial:?}");
    assert!(partial.to_string().starts_with("partial: "));
}

#[test]
fn a_refused_budget_gives_a_partial_result_and_never_a_digest() {
    let (file, start) = sample(0, |_, _, _| {});
    for session_work in [0, 1, 100, 1_000, 10_000] {
        let mut budget = budget();
        let image = PeView::parse(&file, &mut budget).unwrap();
        let mut limits = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
        limits.session_work = session_work;
        limits.redecode_work = session_work / 2;
        let mut analysis = Analysis::with_session_limits(&image, &mut budget, limits);
        let result = Fingerprinter::new(0)
            .fingerprint(&mut analysis, Va(va(start)))
            .unwrap();
        match result {
            Fingerprint::Digest(digest) => {
                assert_eq!(digest, self::digest(digest_of(&file, 0, start)))
            }
            Fingerprint::Partial(Partial {
                cause: Cause::Budget(_),
                callee: None,
            }) => {}
            other => panic!("{session_work}: {other:?}"),
        }
    }
}

#[test]
fn a_parent_budget_that_runs_out_never_gives_a_digest() {
    let (file, start) = sample(0, |_, _, _| {});
    let expected = digest(digest_of(&file, 0, start));
    let mut digests = 0;
    for work in (0..400_000).step_by(997) {
        let mut budget = Budget::new(Limits {
            memory_bytes: 256 << 20,
            work: 512 << 20,
            ..Limits::default()
        });
        let image = PeView::parse(&file, &mut budget).unwrap();
        let mut parent = Budget::new(Limits {
            memory_bytes: 256 << 20,
            work,
            ..Limits::default()
        });
        let mut analysis = Analysis::new(&image, &mut parent);
        match Fingerprinter::new(0).fingerprint(&mut analysis, Va(va(start))) {
            Ok(Fingerprint::Digest(digest)) => {
                assert_eq!(digest, expected);
                digests += 1;
            }
            Ok(Fingerprint::Partial(Partial {
                cause: Cause::Budget(_),
                ..
            }))
            | Err(_) => {}
            Ok(other) => panic!("{work}: {other:?}"),
        }
    }
    assert!(digests > 0);
}

#[test]
fn lines_come_only_with_a_complete_digest() {
    let (file, start) = sample(0, |_, f, l| {
        f.call(l.helper);
    });
    let [(_, all)] = lines_of(&file, 1, &[start]).try_into().unwrap();
    let run = |work: u64| {
        let mut budget = budget();
        let image = PeView::parse(&file, &mut budget).unwrap();
        let mut parent = Budget::new(Limits {
            memory_bytes: 256 << 20,
            work,
            ..Limits::default()
        });
        let mut analysis = Analysis::new(&image, &mut parent);
        let mut lines = Vec::new();
        let result = Fingerprinter::new(1).lines(&mut analysis, Va(va(start)), |_, line| {
            lines.push(line.to_owned())
        });
        (result, lines, analysis.budget().used().work)
    };
    let (_, _, needed) = run(512 << 20);
    let mut refused = 0;
    // Each work limit up to the one that completes, so some refusals come
    // in the middle of the lines of the queried function.
    for work in needed.saturating_sub(2_000)..=needed {
        match run(work) {
            (Ok(Fingerprint::Digest(_)), lines, _) => assert_eq!(lines, all, "{work}"),
            (_, lines, _) => {
                assert!(lines.is_empty(), "{work}: {lines:?}");
                refused += 1;
            }
        }
    }
    assert!(refused > 0);
}

#[test]
fn a_byte_table_counts_its_bytes_only_with_depth() {
    let mut pe = Pe::new();
    let start = 0x1100;
    let table = va(0x4800);
    pe.data[0x800..0x804].copy_from_slice(&[1, 2, 3, 4]);
    Function::new(start)
        .with_abs(&[0x8a, 0x80], table)
        .end()
        .put(&mut pe);
    let plain = pe.build();
    pe.data[0x801] = 9;
    let changed = pe.build();
    assert_eq!(
        digest(digest_of(&plain, 0, start)),
        digest(digest_of(&changed, 0, start))
    );
    assert_ne!(
        digest(digest_of(&plain, 1, start)),
        digest(digest_of(&changed, 1, start))
    );
    let [(_, lines)] = lines_of(&plain, 1, &[start]).try_into().unwrap();
    let expected = format!(
        "mov al, byte ptr [eax + bytes {}]",
        fingerprint::hex(&[&[1, 2, 3, 4][..], &[0; 60]].concat())
    );
    assert_eq!(lines[2], expected);
}

// Depth over call graphs, against an oracle that follows the definition
// without memoization.

/// A call graph laid out as functions of `push ebp; mov ebp, esp`, one
/// direct call per edge in order, and `pop ebp; ret`, or `jmp eax` for a
/// broken function.
struct Graph {
    calls: Vec<Vec<usize>>,
    broken: Vec<bool>,
}

const SLOT: u32 = 0x20;
const FIRST: u32 = 0x1100;

impl Graph {
    fn rva(index: usize) -> u32 {
        FIRST + SLOT * index as u32
    }

    fn image(&self) -> Vec<u8> {
        let mut pe = Pe::new();
        for (index, calls) in self.calls.iter().enumerate() {
            let mut function = Function::new(Self::rva(index));
            for &callee in calls {
                function.call(Self::rva(callee));
            }
            if self.broken[index] {
                function.raw(&[0xff, 0xe0]);
            } else {
                function.end();
            }
            assert!(function.bytes.len() <= SLOT as usize);
            function.put(&mut pe);
        }
        pe.build()
    }

    /// A graph with `count` functions, up to 3 calls each, from `seed`.
    fn random(count: usize, seed: u64, broken: bool) -> Self {
        let mut state = seed;
        let mut next = move || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) as usize
        };
        let calls = (0..count)
            .map(|_| (0..next() % 4).map(|_| next() % count).collect())
            .collect();
        let broken = (0..count).map(|_| broken && next() % 7 == 0).collect();
        Self { calls, broken }
    }
}

/// The definition of the fingerprint at depth `depth` of `f` under `chain`:
/// the depth 0 lines with each call replaced, recursively, with no memo.
fn oracle(
    graph: &Graph,
    plain: &BTreeMap<usize, Result<Vec<String>, ()>>,
    f: usize,
    depth: u32,
    chain: &mut Vec<usize>,
) -> Result<[u8; 32], usize> {
    let lines = plain[&f].as_ref().map_err(|_| f)?;
    if depth == 0 {
        return Ok(oracle_digest(lines));
    }
    chain.push(f);
    let mut replaced = Vec::new();
    let mut calls = graph.calls[f].iter();
    for line in lines {
        if line == "call address" {
            let callee = *calls.next().unwrap();
            let token = match chain.iter().position(|&g| g == callee) {
                Some(position) => format!("function recursion {position}"),
                None => match oracle(graph, plain, callee, depth - 1, chain) {
                    Ok(digest) => format!("function {}", fingerprint::hex(&digest)),
                    Err(culprit) => {
                        chain.pop();
                        return Err(culprit);
                    }
                },
            };
            replaced.push(format!("call {token}"));
        } else if let Some(offset) = line.strip_prefix("call +") {
            // A call to itself stays inside the function.
            assert_eq!(offset, "0x0");
            replaced.push(line.clone());
            calls.next();
        } else {
            replaced.push(line.clone());
        }
    }
    chain.pop();
    Ok(oracle_digest(&replaced))
}

fn plain_lines(graph: &Graph, file: &[u8]) -> BTreeMap<usize, Result<Vec<String>, ()>> {
    let starts: Vec<u32> = (0..graph.calls.len()).map(Graph::rva).collect();
    lines_of(file, 0, &starts)
        .into_iter()
        .enumerate()
        .map(|(index, (result, lines))| {
            let lines = match result {
                Fingerprint::Digest(_) => Ok(lines),
                _ => Err(()),
            };
            (index, lines)
        })
        .collect()
}

fn expected(graph: &Graph, file: &[u8], depth: u32) -> Vec<Fingerprint> {
    let plain = plain_lines(graph, file);
    (0..graph.calls.len())
        .map(|f| match oracle(graph, &plain, f, depth, &mut Vec::new()) {
            Ok(digest) => Fingerprint::Digest(digest),
            Err(culprit) => Fingerprint::Partial(Partial {
                callee: (culprit != f).then(|| Va(va(Graph::rva(culprit)))),
                cause: match digest_of(file, 0, Graph::rva(culprit)) {
                    Fingerprint::Partial(partial) => partial.cause,
                    other => panic!("{other:?}"),
                },
            }),
        })
        .collect()
}

fn actual(file: &[u8], depth: u32, order: &[usize]) -> Vec<Fingerprint> {
    let count = order.iter().max().map_or(0, |&f| f + 1);
    let mut budget = budget();
    let image = PeView::parse(file, &mut budget).unwrap();
    let mut analysis = Analysis::new(&image, &mut budget);
    let mut fingerprinter = Fingerprinter::new(depth);
    let mut results = vec![Fingerprint::NotAStart; count];
    for &f in order {
        results[f] = fingerprinter
            .fingerprint(&mut analysis, Va(va(Graph::rva(f))))
            .unwrap();
    }
    results
}

#[test]
fn depth_matches_the_oracle_on_random_graphs_in_any_order() {
    let (mut callees, mut digests) = (0, 0);
    for seed in 0..24 {
        let graph = Graph::random(12, seed, seed % 3 == 0);
        let file = graph.image();
        for depth in 0..4 {
            let expected = expected(&graph, &file, depth);
            let forward: Vec<usize> = (0..12).collect();
            let backward: Vec<usize> = (0..12).rev().collect();
            let mixed: Vec<usize> = (0..12).map(|i| (i * 5 + seed as usize) % 12).collect();
            for order in [&forward, &backward, &mixed] {
                assert_eq!(
                    actual(&file, depth, order),
                    expected,
                    "seed {seed} depth {depth} order {order:?}"
                );
            }
            for (f, expected) in expected.iter().enumerate() {
                assert_eq!(
                    actual(&file, depth, &[f])[f],
                    *expected,
                    "seed {seed} alone {f}"
                );
            }
            for result in &expected {
                match result {
                    Fingerprint::Digest(_) if depth > 0 => digests += 1,
                    Fingerprint::Partial(Partial {
                        callee: Some(_), ..
                    }) => callees += 1,
                    _ => {}
                }
            }
        }
    }
    // The graphs reach both outcomes.
    assert!(callees > 20 && digests > 100, "{callees} {digests}");
}

#[test]
fn a_cycle_counts_as_recursion_at_its_position_in_the_chain() {
    // 0 calls 1, 1 calls 2, 2 calls 0 and itself.
    let graph = Graph {
        calls: vec![vec![1], vec![2], vec![0, 2]],
        broken: vec![false; 3],
    };
    let file = graph.image();
    let [(_, root)] = lines_of(&file, 3, &[Graph::rva(0)]).try_into().unwrap();
    let plain = plain_lines(&graph, &file);
    let third = oracle_digest(&[
        "push ebp".to_owned(),
        "mov ebp, esp".to_owned(),
        "call function recursion 0".to_owned(),
        "call +0x0".to_owned(),
        "pop ebp".to_owned(),
        "ret ".to_owned(),
    ]);
    assert_eq!(
        oracle(&graph, &plain, 2, 1, &mut vec![0, 1]).unwrap(),
        third,
        "the oracle and the hand-written text agree"
    );
    assert!(root[2].starts_with("call function "));
    assert_eq!(actual(&file, 3, &[0, 1, 2]), expected(&graph, &file, 3));
}

#[test]
fn a_partial_callee_names_the_deepest_failing_function() {
    // 0 calls 1 and 2, 1 calls 3, 3 is broken.
    let graph = Graph {
        calls: vec![vec![1, 2], vec![3], vec![], vec![]],
        broken: vec![false, false, false, true],
    };
    let file = graph.image();
    let results = actual(&file, 2, &[0, 1, 2, 3]);
    let Fingerprint::Partial(partial) = results[0] else {
        panic!("{:?}", results[0])
    };
    assert_eq!(partial.callee, Some(Va(va(Graph::rva(3)))));
    assert!(
        partial
            .to_string()
            .starts_with(&format!("partial: callee 0x{:08x} ", va(Graph::rva(3))))
    );
    // At depth 1 the broken function is not reached.
    assert!(matches!(actual(&file, 1, &[0])[0], Fingerprint::Digest(_)));
}

#[test]
fn a_long_chain_needs_no_native_recursion() {
    // 0 calls 1 calls 2 ... and the last calls 0.
    let count = 200;
    let graph = Graph {
        calls: (0..count).map(|f| vec![(f + 1) % count]).collect(),
        broken: vec![false; count],
    };
    let file = graph.image();
    let depth = count as u32 + 5;
    let results = std::thread::Builder::new()
        .stack_size(256 << 10)
        .spawn(move || actual(&file, depth, &[0]))
        .unwrap()
        .join()
        .unwrap();
    assert!(matches!(results[0], Fingerprint::Digest(_)));
}

#[test]
fn a_parent_refusal_inside_a_deep_chain_never_gives_a_digest() {
    // 0 calls 1 calls 2 ... and the last calls 0 and 1, so every frame scans
    // a long chain and every key has ancestors.
    let count = 48;
    let graph = Graph {
        calls: (0..count)
            .map(|f| {
                if f + 1 < count {
                    vec![f + 1]
                } else {
                    vec![0, 1]
                }
            })
            .collect(),
        broken: vec![false; count],
    };
    let file = graph.image();
    let depth = count as u32;
    let run = |memory: u64, work: u64| {
        let mut budget = budget();
        let image = PeView::parse(&file, &mut budget).unwrap();
        let mut parent = Budget::new(Limits {
            memory_bytes: memory,
            work,
            ..Limits::default()
        });
        let mut analysis = Analysis::new(&image, &mut parent);
        let result = Fingerprinter::new(depth).fingerprint(&mut analysis, Va(va(Graph::rva(0))));
        (result, analysis.budget().used())
    };
    let (full, used) = run(256 << 20, 512 << 20);
    let full = digest(full.unwrap());
    let (mut works, mut memories) = (0, 0);
    let limits = (0..=200).flat_map(|step| {
        [
            (256 << 20, used.work * step / 200),
            (used.memory_bytes * step / 200, 512 << 20),
        ]
    });
    for (memory, work) in limits {
        match run(memory, work).0 {
            Ok(Fingerprint::Digest(digest)) => assert_eq!(digest, full),
            Ok(Fingerprint::Partial(Partial {
                cause: Cause::Budget(resource),
                ..
            })) => match resource {
                CfgResource::ParentWork => works += 1,
                CfgResource::ParentMemory => memories += 1,
                _ => {}
            },
            Ok(other) => panic!("{memory} {work}: {other:?}"),
            Err(_) => {}
        }
    }
    // Both counters refuse inside the evaluation.
    assert!(works > 10 && memories > 10, "{works} {memories}");
}

#[test]
fn a_depth_past_every_chain_gives_the_same_fingerprints() {
    let graph = Graph::random(12, 7, false);
    let file = graph.image();
    let order: Vec<usize> = (0..12).collect();
    let deep = actual(&file, 13, &order);
    assert_eq!(actual(&file, u32::MAX, &order), deep);
    assert!(
        deep.iter()
            .all(|result| matches!(result, Fingerprint::Digest(_)))
    );
}

/// Parent work of one query of the first function of a lattice of `layers`
/// layers of two functions, each calling both of the next layer.
fn lattice_work(layers: usize) -> u64 {
    let count = 2 * layers + 1;
    let calls = (0..count)
        .map(|f| {
            if f + 2 >= count {
                vec![]
            } else {
                let next = (f / 2 + 1) * 2;
                vec![next, next + 1]
            }
        })
        .collect();
    let graph = Graph {
        calls,
        broken: vec![false; count],
    };
    let file = graph.image();
    let mut budget = budget();
    let image = PeView::parse(&file, &mut budget).unwrap();
    let mut analysis = Analysis::new(&image, &mut budget);
    let before = analysis.budget().used().work;
    let result = Fingerprinter::new(layers as u32 + 1)
        .fingerprint(&mut analysis, Va(va(Graph::rva(0))))
        .unwrap();
    assert!(matches!(result, Fingerprint::Digest(_)), "{result:?}");
    let parent = analysis.budget().used().work - before;
    let (stats, _) = analysis.session_stats().unwrap();
    parent + stats.construction_work + stats.query_work
}

#[test]
fn the_work_grows_with_the_functions_reached_not_with_the_paths() {
    // 2^layers paths, 2 * layers + 1 functions.
    let small = lattice_work(6);
    let large = lattice_work(12);
    assert!(large < 3 * small, "{small} {large}");
}

#[test]
fn depth_decodes_each_function_once() {
    // 0 calls 1 to 5, each of them calls 5 more, and those call 125 leaves.
    let calls: Vec<Vec<usize>> = (0..156)
        .map(|f| match f {
            0 => (1..=5).collect(),
            1..31 => (0..5).map(|k| 6 + (f - 1) * 5 + k).collect(),
            _ => Vec::new(),
        })
        .collect();
    let graph = Graph {
        calls,
        broken: vec![false; 156],
    };
    let file = graph.image();
    // The prologue, one call per edge and `pop ebp; ret`.
    let instructions = |f: usize| 4 + graph.calls[f].len() as u64;
    for (depth, reached) in [(0u32, 1usize), (1, 6), (2, 31), (3, 156)] {
        let mut budget = budget();
        let image = PeView::parse(&file, &mut budget).unwrap();
        let mut analysis = Analysis::new(&image, &mut budget);
        let result = Fingerprinter::new(depth)
            .fingerprint(&mut analysis, Va(va(Graph::rva(0))))
            .unwrap();
        assert!(matches!(result, Fingerprint::Digest(_)), "{result:?}");
        let (stats, _) = analysis.session_stats().unwrap();
        let once: u64 = (0..reached).map(instructions).sum();
        assert_eq!(stats.redecoded_instructions, once, "depth {depth}");
    }
}

fn oracle_digest(lines: &[String]) -> [u8; 32] {
    let mut text = DOMAIN.to_owned();
    for line in lines {
        text.push('\n');
        text.push_str(line);
    }
    sha256(text.as_bytes())
}

/// SHA-256 for the oracle, written apart from the crate's.
fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut message = data.to_vec();
    message.push(0x80);
    while message.len() % 64 != 56 {
        message.push(0);
    }
    message.extend_from_slice(&(data.len() as u64 * 8).to_be_bytes());
    for block in message.chunks(64) {
        let mut w = [0u32; 64];
        for t in 0..64 {
            w[t] = if t < 16 {
                u32::from_be_bytes(block[4 * t..4 * t + 4].try_into().unwrap())
            } else {
                let s0 = w[t - 15].rotate_right(7) ^ w[t - 15].rotate_right(18) ^ (w[t - 15] >> 3);
                let s1 = w[t - 2].rotate_right(17) ^ w[t - 2].rotate_right(19) ^ (w[t - 2] >> 10);
                w[t - 16]
                    .wrapping_add(s0)
                    .wrapping_add(w[t - 7])
                    .wrapping_add(s1)
            };
        }
        let mut v = h;
        for t in 0..64 {
            let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7]
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[t])
                .wrapping_add(w[t]);
            let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
            let maj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            let t2 = s0.wrapping_add(maj);
            v = [
                t1.wrapping_add(t2),
                v[0],
                v[1],
                v[2],
                v[3].wrapping_add(t1),
                v[4],
                v[5],
                v[6],
            ];
        }
        for (state, value) in h.iter_mut().zip(v) {
            *state = state.wrapping_add(value);
        }
    }
    let mut out = [0u8; 32];
    for (chunk, word) in out.chunks_mut(4).zip(h) {
        chunk.copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// The name beside a digest is paid for as it is read and as it is shown, and
/// a quota that ends there leaves no part of the line.
#[test]
fn the_name_beside_a_digest_is_paid_for_before_the_line() {
    let run = |name: &str, times: usize, work: u64| {
        let mut pe = Pe::new();
        Function::new(0x1000).end().put(&mut pe);
        pe.export(name, 0x1000);
        let data = pe.build();
        let mut budget = Budget::new(Limits {
            work,
            ..Budget::default().limits()
        });
        let image = PeView::parse(&data, &mut budget).unwrap();
        let mut out = Vec::new();
        let asked = vec![format!("{:x}", va(0x1000)); times];
        let ended = fingerprint::run(&mut out, &image, &asked, 0, &mut budget).is_err();
        (budget.used(), String::from_utf8(out).unwrap(), ended)
    };
    let all = Budget::default().limits().work;
    let step = |name: &str| {
        let ((once, text, _), (twice, again, _)) = (run(name, 1, all), run(name, 2, all));
        assert_eq!(again, text.repeat(2));
        assert!(text.starts_with("v2:"), "{text}");
        (
            twice.work - once.work,
            twice.memory_bytes - once.memory_bytes,
        )
    };
    let short = step("a");
    for bytes in [1_000, 3_000u64] {
        let long = step(&"\u{1}".repeat(bytes as usize));
        assert_eq!(long.0 - short.0, 5 * bytes - 2);
        assert_eq!(long.1 - short.1, 4 * bytes - 1);
    }
    let name = "\u{1}".repeat(3_000);
    let whole = run(&name, 1, all).0.work;
    for work in [whole - 1, whole - 7_000, whole - 14_000] {
        let (_, text, ended) = run(&name, 1, work);
        assert!(ended && text.is_empty(), "{work} {text}");
    }
    assert!(!run(&name, 1, whole).2);
}
