#![forbid(unsafe_code)]

use bpl_xref::{Budget, DfmOptions, Limits, PeView, TableState, dfm_command};

const OPTIONAL: usize = 0x98;
const RAW: usize = 0x200;
const BASE: u64 = 0x400000;
const TEXT_RVA: u32 = 0x1000;
const EDATA_RVA: u32 = 0x2000;
const RSRC_RVA: u32 = 0x3000;

fn put_u16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put_u32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

fn image(text: &[u8], edata: &[u8], rsrc: &[u8]) -> Vec<u8> {
    let sections: [(&[u8], u32, &[u8], u32); 3] = [
        (b".text", TEXT_RVA, text, 0x60000020),
        (b".edata", EDATA_RVA, edata, 0x40000040),
        (b".rsrc", RSRC_RVA, rsrc, 0x40000040),
    ];
    let mut raw_offsets = Vec::new();
    let mut raw_size = 0x400;
    for (_, _, body, _) in &sections {
        raw_offsets.push(raw_size);
        raw_size += body.len().div_ceil(RAW) * RAW;
    }
    let mut data = vec![0u8; raw_size];
    data[..2].copy_from_slice(b"MZ");
    put_u32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    put_u16(&mut data, 0x84, 0x14c);
    put_u16(&mut data, 0x86, sections.len() as u16);
    let section_table = OPTIONAL + 96 + 16 * 8;
    put_u16(&mut data, 0x94, (section_table - OPTIONAL) as u16);
    put_u16(&mut data, OPTIONAL, 0x10b);
    put_u32(&mut data, OPTIONAL + 28, BASE as u32);
    put_u32(&mut data, OPTIONAL + 32, 0x1000);
    put_u32(&mut data, OPTIONAL + 36, RAW as u32);
    let mut end = 0u32;
    for (_, rva, body, _) in &sections {
        end = end.max(rva + body.len() as u32);
    }
    put_u32(&mut data, OPTIONAL + 56, end.next_multiple_of(0x1000));
    put_u32(&mut data, OPTIONAL + 60, 0x400);
    put_u32(&mut data, OPTIONAL + 92, 16);
    put_u32(&mut data, OPTIONAL + 96, EDATA_RVA);
    put_u32(&mut data, OPTIONAL + 96 + 4, edata.len() as u32);
    put_u32(&mut data, OPTIONAL + 96 + 2 * 8, RSRC_RVA);
    put_u32(&mut data, OPTIONAL + 96 + 2 * 8 + 4, rsrc.len() as u32);
    for (index, (name, rva, body, characteristics)) in sections.iter().enumerate() {
        let header = section_table + index * 40;
        data[header..header + name.len()].copy_from_slice(name);
        put_u32(&mut data, header + 8, body.len() as u32);
        put_u32(&mut data, header + 12, *rva);
        put_u32(&mut data, header + 16, body.len() as u32);
        put_u32(&mut data, header + 20, raw_offsets[index] as u32);
        put_u32(&mut data, header + 36, *characteristics);
        let start = raw_offsets[index];
        data[start..start + body.len()].copy_from_slice(body);
    }
    data
}

fn patch_u32_rva(data: &mut [u8], rva: u32, value: u32) {
    let count = u16::from_le_bytes([data[0x86], data[0x87]]) as usize;
    let table = OPTIONAL + 96 + 16 * 8;
    for index in 0..count {
        let header = table + index * 40;
        let start = u32::from_le_bytes([
            data[header + 12],
            data[header + 13],
            data[header + 14],
            data[header + 15],
        ]);
        let size = u32::from_le_bytes([
            data[header + 8],
            data[header + 9],
            data[header + 10],
            data[header + 11],
        ]);
        if rva >= start && rva < start + size {
            let raw = u32::from_le_bytes([
                data[header + 20],
                data[header + 21],
                data[header + 22],
                data[header + 23],
            ]);
            put_u32(data, (raw + rva - start) as usize, value);
            return;
        }
    }
}

#[derive(Default)]
struct Section {
    body: Vec<u8>,
}

impl Section {
    fn va(&self, rva: u32) -> u64 {
        BASE + u64::from(rva) + self.body.len() as u64
    }

    fn align(&mut self, units: usize) {
        while !self.body.len().is_multiple_of(units) {
            self.body.push(0);
        }
    }

    fn put(&mut self, raw: &[u8]) -> u64 {
        let va = self.va(TEXT_RVA);
        self.body.extend_from_slice(raw);
        va
    }

    fn u16(&mut self, value: u16) -> u64 {
        self.put(&value.to_le_bytes())
    }

    fn u32(&mut self, value: u32) -> u64 {
        self.put(&value.to_le_bytes())
    }

    fn ptr(&mut self, va: u64) -> u64 {
        self.u32(va as u32)
    }

    fn short_string(&mut self, text: &str) -> u64 {
        let mut encoded = Vec::with_capacity(text.len() + 1);
        encoded.push(text.len() as u8);
        encoded.extend_from_slice(text.as_bytes());
        self.put(&encoded)
    }
}

struct Vmt {
    #[allow(dead_code)]
    vmt: u64,
    cell: u64,
}

#[allow(clippy::too_many_arguments)]
fn vmt(section: &mut Section, class: &str, parent_cell: u64, method_table: u64) -> Vmt {
    let name = section.short_string(class);
    section.align(4);
    let cell = section.va(TEXT_RVA);
    let vmt = cell + 4 * 19;
    let mut slots = vec![0u64; 19];
    slots[0] = vmt;
    slots[6] = method_table;
    slots[8] = name;
    slots[9] = 0x3B0;
    slots[10] = parent_cell;
    for slot in slots {
        section.ptr(slot);
    }
    section.u32(0);
    Vmt { vmt, cell }
}

fn method_table(section: &mut Section, methods: &[(&str, u64)]) -> u64 {
    section.align(4);
    let at = section.u16(methods.len() as u16);
    for (name, code) in methods {
        section.u16((7 + name.len()) as u16);
        section.ptr(*code);
        section.short_string(name);
    }
    at
}

fn export_section(functions: &[(&str, u64)]) -> Vec<u8> {
    let count = functions.len();
    let functions_rva = EDATA_RVA + 40;
    let names_rva = functions_rva + 4 * count as u32;
    let ordinals_rva = names_rva + 4 * count as u32;
    let strings_rva = ordinals_rva + 2 * count as u32;
    let mut body = vec![0u8; 40];
    let mut strings = Vec::new();
    let mut name_rvas = Vec::new();
    for (name, _) in functions {
        name_rvas.push(strings_rva + strings.len() as u32);
        strings.extend_from_slice(name.as_bytes());
        strings.push(0);
    }
    for (_, va) in functions {
        body.extend_from_slice(&((*va - BASE) as u32).to_le_bytes());
    }
    for rva in &name_rvas {
        body.extend_from_slice(&rva.to_le_bytes());
    }
    for index in 0..count {
        body.extend_from_slice(&(index as u16).to_le_bytes());
    }
    body.extend_from_slice(&strings);
    put_u32(&mut body, 12, 0);
    put_u32(&mut body, 16, 1);
    put_u32(&mut body, 20, count as u32);
    put_u32(&mut body, 24, count as u32);
    put_u32(&mut body, 28, functions_rva);
    put_u32(&mut body, 32, names_rva);
    put_u32(&mut body, 36, ordinals_rva);
    body
}

fn short_string_bytes(text: &str) -> Vec<u8> {
    let mut out = Vec::with_capacity(text.len() + 1);
    out.push(text.len() as u8);
    out.extend_from_slice(text.as_bytes());
    out
}

fn ident(name: &str, value: &str) -> Vec<u8> {
    let mut out = short_string_bytes(name);
    out.push(7);
    out.extend(short_string_bytes(value));
    out
}

fn collection(name: &str, items: Vec<Vec<u8>>) -> Vec<u8> {
    let mut out = short_string_bytes(name);
    out.push(14);
    for item in items {
        out.extend(item);
    }
    out.push(0);
    out
}

fn collection_item(index: Option<u8>, props: &[(&str, &str)]) -> Vec<u8> {
    let mut out = Vec::new();
    if let Some(index) = index {
        out.push(2);
        out.push(index);
    }
    out.push(1);
    for (name, value) in props {
        out.extend(ident(name, value));
    }
    out.push(0);
    out
}

fn object(class: &str, name: &str, props: Vec<Vec<u8>>, children: Vec<Vec<u8>>) -> Vec<u8> {
    let mut out = short_string_bytes(class);
    out.extend(short_string_bytes(name));
    for prop in props {
        out.extend(prop);
    }
    out.push(0);
    for child in children {
        out.extend(child);
    }
    out.push(0);
    out
}

fn form(class: &str, name: &str, props: Vec<Vec<u8>>, children: Vec<Vec<u8>>) -> Vec<u8> {
    let mut out = b"TPF0".to_vec();
    out.extend(object(class, name, props, children));
    out
}

fn resource_section(forms: &[Vec<u8>]) -> Vec<u8> {
    let lang_start = (0x28 + 8 * forms.len() as u32).next_multiple_of(4);
    let data_start = lang_start + 0x18 * forms.len() as u32;
    let payload_start = data_start + 0x10 * forms.len() as u32;
    let mut body = vec![0u8; payload_start as usize];
    put_u16(&mut body, 12, 0);
    put_u16(&mut body, 14, 1);
    put_u32(&mut body, 16, 10);
    put_u32(&mut body, 20, 0x8000_0000 | 0x18);
    put_u16(&mut body, 0x18 + 12, 0);
    put_u16(&mut body, 0x18 + 14, forms.len() as u16);
    for (index, _) in forms.iter().enumerate() {
        let entry = 0x18 + 16 + index * 8;
        put_u32(&mut body, entry, (index + 1) as u32);
        put_u32(
            &mut body,
            entry + 4,
            0x8000_0000 | (lang_start + 0x18 * index as u32),
        );
        let lang = lang_start as usize + 0x18 * index;
        put_u16(&mut body, lang + 12, 0);
        put_u16(&mut body, lang + 14, 1);
        put_u32(&mut body, lang + 16, 0x409);
        put_u32(&mut body, lang + 20, data_start + 0x10 * index as u32);
        let data = data_start as usize + 0x10 * index;
        put_u32(&mut body, data, RSRC_RVA + payload_start);
        put_u32(&mut body, data + 4, 0);
        put_u32(&mut body, data + 8, 0);
    }
    let mut payload: Vec<u8> = Vec::new();
    for form in forms {
        payload.extend(form);
    }
    body.extend(payload);
    // Fix each data entry size and payload RVA after the payload order is known.
    let mut offset = payload_start;
    for (index, form) in forms.iter().enumerate() {
        let data = data_start as usize + 0x10 * index;
        put_u32(&mut body, data, RSRC_RVA + offset);
        put_u32(&mut body, data + 4, form.len() as u32);
        offset += form.len() as u32;
    }
    body
}

fn build() -> Vec<u8> {
    build_with(false)
}

fn build_with_invalid() -> Vec<u8> {
    build_with(true)
}

fn build_with(extra: bool) -> Vec<u8> {
    let mut text = Section::default();
    let local_code = text.va(TEXT_RVA);
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let base_only = text.va(TEXT_RVA);
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let base_run = text.va(TEXT_RVA);
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let derived_run = text.va(TEXT_RVA);
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let partial_run = text.va(TEXT_RVA);
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let candidate = text.va(TEXT_RVA);
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let clone_one = text.va(TEXT_RVA);
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let clone_two = text.va(TEXT_RVA);
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let uncertain_base_run = text.va(TEXT_RVA);
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let uncertain_base_only = text.va(TEXT_RVA);
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let mixed_valid = text.va(TEXT_RVA);
    text.put(b"\x55\x8b\xec\x5d\xc3");

    let base_methods = method_table(&mut text, &[("BaseOnly", base_only), ("Run", base_run)]);
    let base = vmt(&mut text, "TBase", 0, base_methods);
    let derived_methods = method_table(&mut text, &[("Run", derived_run)]);
    let derived = vmt(&mut text, "TDerived", base.cell, derived_methods);
    let _form_class = vmt(&mut text, "TFormEvents", derived.cell, 0);

    // Second entry claims more bytes than the table has, so the table is
    // partially recovered after the first method.
    text.align(4);
    let partial_methods = text.u16(2);
    text.u16((7 + 3) as u16);
    text.ptr(partial_run);
    text.short_string("Run");
    text.u16(0xffff);
    text.ptr(partial_run);
    text.short_string("X");
    let partial = vmt(&mut text, "TPartial", 0, partial_methods);
    let _partial_form = vmt(&mut text, "TPartialForm", partial.cell, 0);

    let uncertain_base_methods = method_table(&mut text, &[("Run", uncertain_base_run)]);
    let uncertain_base = vmt(&mut text, "TUncertainBase", 0, uncertain_base_methods);
    text.align(4);
    let uncertain_derived_methods = text.u16(2);
    text.u16((7 + 8) as u16);
    text.ptr(uncertain_base_only);
    text.short_string("BaseOnly");
    text.u16(0xffff);
    text.ptr(uncertain_base_only);
    text.short_string("X");
    let uncertain_derived = vmt(
        &mut text,
        "TUncertainDerived",
        uncertain_base.cell,
        uncertain_derived_methods,
    );
    let _uncertain_form = vmt(&mut text, "TUncertainForm", uncertain_derived.cell, 0);

    let bad_methods = method_table(&mut text, &[("Bad", BASE + 0x7FFF_0000)]);
    let bad_published = vmt(&mut text, "TBadPublished", 0, bad_methods);
    let _bad_published_form = vmt(&mut text, "TBadPublishedForm", bad_published.cell, 0);

    let mut export_list = vec![
        ("@Uevents@TFormEvents@LocalHandler$qqrv", local_code),
        ("@Uevents@TA@Run$qqrv", candidate),
        ("@Uevents@TB@Run$qqrv", candidate),
        ("@Uone@TClone@Run$qqrv", clone_one),
        ("@Utwo@TClone@Run$qqrv", clone_two),
        ("@Ualiasone@TAlias@Run$qqrv", candidate),
        ("@Ualiastwo@TAlias@Run$qqrv", candidate),
        ("@Uvalid@TMixed@Run$qqrv", mixed_valid),
    ];
    if extra {
        export_list.push(("@Ubad@TBad@Run$qqrv", BASE + 0x7FFF_0000));
        export_list.push(("@Uinvalid@TMixed@Run$qqrv", BASE + 0x7FFF_0000));
    }
    let exports = export_section(&export_list);

    let events_form = form(
        "TFormEvents",
        "FForm",
        vec![
            ident("OnLocal", "LocalHandler"),
            ident("OnInherited", "BaseOnly"),
            ident("OnOverride", "Run"),
            ident("BeforeOpen", "Run"),
            collection(
                "Columns",
                vec![collection_item(Some(0), &[("OnAction", "BaseOnly")])],
            ),
        ],
        vec![object(
            "TButton",
            "BtnSave",
            vec![ident("OnClick", "GhostHandler")],
            Vec::new(),
        )],
    );
    let ambiguous = form(
        "TNoClass",
        "FAmbiguous",
        vec![ident("OnRun", "Run")],
        Vec::new(),
    );
    let partial_form = form(
        "TPartialForm",
        "FPartial",
        vec![ident("OnRun", "Run")],
        Vec::new(),
    );
    let clone_form = form("TClone", "FClone", vec![ident("OnRun", "Run")], Vec::new());
    let alias_form = form("TAlias", "FAlias", vec![ident("OnRun", "Run")], Vec::new());
    let uncertain_form = form(
        "TUncertainForm",
        "FUncertain",
        vec![ident("OnBaseOnly", "BaseOnly"), ident("OnRun", "Run")],
        Vec::new(),
    );
    let bad_published_form = form(
        "TBadPublishedForm",
        "FBadPub",
        vec![ident("OnBad", "Bad")],
        Vec::new(),
    );
    let bad_export_form = form(
        "TBad",
        "FBadExport",
        vec![ident("OnRun", "Run")],
        Vec::new(),
    );
    let mixed_form = form("TMixed", "FMixed", vec![ident("OnRun", "Run")], Vec::new());
    let mut forms = vec![
        events_form,
        ambiguous,
        partial_form,
        clone_form,
        alias_form,
        uncertain_form,
        bad_published_form,
        mixed_form,
    ];
    if extra {
        forms.push(bad_export_form);
    }
    let resources = resource_section(&forms);
    image(&text.body, &exports, &resources)
}

fn parse(data: &[u8]) -> (PeView<'_>, Budget) {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    (view, budget)
}

fn dfm(
    view: &PeView<'_>,
    options: &DfmOptions,
    budget: &mut Budget,
) -> (String, bpl_xref::DfmReport) {
    let mut out = Vec::new();
    let report = dfm_command(&mut out, view, options, budget).unwrap();
    (String::from_utf8(out).unwrap(), report)
}

#[test]
fn associates_local_inherited_overridden_and_unresolved_events() {
    let data = build();
    let (view, mut budget) = parse(&data);
    let options = DfmOptions {
        forms: Vec::new(),
        all: false,
        events: true,
        json: false,
        no_geometry: false,
    };
    let (text, _) = dfm(&view, &options, &mut budget);
    assert!(text.contains("OnLocal = LocalHandler"));
    assert!(text.contains("TBase.BaseOnly (published)"));
    assert!(text.contains("TDerived.Run (published)"));
    assert!(text.contains("Columns[0].OnAction = BaseOnly"));
    assert!(text.contains("TBase.BaseOnly (published)"));
    assert!(text.contains("BtnSave.OnClick = GhostHandler"));
    assert!(text.contains("no exported or published method with that name"));
}

#[test]
fn lists_candidates_without_choosing_when_the_form_has_no_class() {
    let data = build();
    let (view, mut budget) = parse(&data);
    let options = DfmOptions {
        forms: Vec::new(),
        all: false,
        events: true,
        json: false,
        no_geometry: false,
    };
    let (text, _) = dfm(&view, &options, &mut budget);
    let ambiguous = text
        .split("FAmbiguous.OnRun = Run")
        .nth(1)
        .expect("ambiguous form events")
        .split("\n3  ")
        .next()
        .expect("ambiguous section");
    assert!(ambiguous.contains("? 0x"));
    assert!(ambiguous.contains("@Uevents@TA@Run$qqrv"));
    assert!(ambiguous.contains("@Uevents@TB@Run$qqrv"));
    assert!(!ambiguous.contains("(published)"));
}

#[test]
fn uses_partial_method_tables_and_reports_the_state() {
    let data = build();
    let (view, mut budget) = parse(&data);
    let options = DfmOptions {
        forms: Vec::new(),
        all: false,
        events: true,
        json: false,
        no_geometry: false,
    };
    let (text, report) = dfm(&view, &options, &mut budget);
    assert!(text.contains("FPartial.OnRun = Run"));
    assert!(text.contains("TPartial.Run (published)"));
    let events = report.events.expect("event report");
    assert_eq!(events.methods.state, TableState::Partial);
}

#[test]
fn default_listing_counts_non_on_events_known_to_the_class() {
    let data = build();
    let (view, mut budget) = parse(&data);
    let options = DfmOptions {
        forms: Vec::new(),
        all: false,
        events: false,
        json: false,
        no_geometry: false,
    };
    let (text, _) = dfm(&view, &options, &mut budget);
    let line = text
        .lines()
        .find(|line| line.contains("FForm: TFormEvents"))
        .expect("form listing");
    assert!(line.contains("6 events"), "{line}");
}

fn section(text: &str, id: u32, next: u32) -> &str {
    let marker = format!("{id}  ");
    let start = text.find(&marker).expect("form section");
    let rest = &text[start..];
    match rest.find(&format!("\n{next}  ")) {
        Some(end) => &rest[..end],
        None => rest,
    }
}

#[test]
fn homonymous_classes_in_different_units_are_not_proven() {
    let data = build();
    let (view, mut budget) = parse(&data);
    let options = DfmOptions {
        forms: Vec::new(),
        all: false,
        events: true,
        json: false,
        no_geometry: false,
    };
    let (text, _) = dfm(&view, &options, &mut budget);
    let clone = section(&text, 4, 5);
    assert!(clone.contains("? 0x"));
    assert!(clone.contains("@Uone@TClone@Run$qqrv"));
    assert!(clone.contains("@Utwo@TClone@Run$qqrv"));
    assert!(clone.contains("owning unit is ambiguous"));
    assert!(!clone.lines().any(|line| line.starts_with("    0x")));

    let alias = section(&text, 5, 6);
    assert!(alias.contains("@Ualiasone@TAlias@Run$qqrv"));
    assert!(alias.contains("@Ualiastwo@TAlias@Run$qqrv"));
    assert!(!alias.contains('?'));
}

#[test]
fn invalid_exported_and_published_targets_are_not_proven() {
    let data = build_with_invalid();
    let (view, mut budget) = parse(&data);
    let options = DfmOptions {
        forms: Vec::new(),
        all: false,
        events: true,
        json: false,
        no_geometry: false,
    };
    let (text, report) = dfm(&view, &options, &mut budget);
    let bad_published = section(&text, 7, 8);
    assert!(bad_published.contains("(published, outside code)"));
    assert!(bad_published.contains("no file-backed code"));
    let bad_export = section(&text, 9, 10);
    assert!(!bad_export.contains("@Ubad@TBad@Run$qqrv"));
    assert!(bad_export.contains("? 0x"));
    let events = report.events.expect("event report");
    assert!(
        events.skipped_targets >= 2,
        "skipped {}",
        events.skipped_targets
    );
}

#[test]
fn partial_derived_table_keeps_recovered_hits_and_marks_absence_uncertain() {
    let data = build();
    let (view, mut budget) = parse(&data);
    let options = DfmOptions {
        forms: Vec::new(),
        all: false,
        events: true,
        json: false,
        no_geometry: false,
    };
    let (text, _) = dfm(&view, &options, &mut budget);
    let uncertain = section(&text, 6, 7);
    assert!(uncertain.contains("TUncertainDerived.BaseOnly (published)"));
    assert!(uncertain.contains(
        "is not proven because the published table or ancestry of TUncertainDerived is incomplete"
    ));
    assert!(!uncertain.contains("TUncertainBase.Run (published)"));
}

#[test]
fn tiny_budgets_fail_cleanly_during_event_resolution() {
    let data = build();
    let (view, _) = parse(&data);
    for memory in [1u64, 4096] {
        let mut budget = Budget::new(Limits {
            memory_bytes: memory,
            work: u64::MAX,
            ..Limits::default()
        });
        let options = DfmOptions {
            forms: Vec::new(),
            all: false,
            events: true,
            json: false,
            no_geometry: false,
        };
        let mut out = Vec::new();
        assert!(dfm_command(&mut out, &view, &options, &mut budget).is_err());
    }
}

#[test]
fn mixed_valid_and_invalid_exports_are_not_proven() {
    let data = build_with_invalid();
    let (view, mut budget) = parse(&data);
    let options = DfmOptions {
        forms: Vec::new(),
        all: false,
        events: true,
        json: false,
        no_geometry: false,
    };
    let (text, _) = dfm(&view, &options, &mut budget);
    let mixed = section(&text, 8, 9);
    assert!(mixed.contains("? 0x"));
    assert!(mixed.contains("@Uvalid@TMixed@Run$qqrv"));
    assert!(mixed.contains("@Uinvalid@TMixed@Run$qqrv (exported, invalid export)"));
    assert!(mixed.contains("have no file-backed code"));
    assert!(!mixed.lines().any(|line| line.starts_with("    0x")));
}

#[test]
fn a_partial_export_table_does_not_prove_a_match() {
    let mut data = build();
    // The name table count no longer matches the available pointers.
    patch_u32_rva(&mut data, EDATA_RVA + 24, 99);
    let (view, mut budget) = parse(&data);
    let options = DfmOptions {
        forms: Vec::new(),
        all: false,
        events: true,
        json: false,
        no_geometry: false,
    };
    let (text, report) = dfm(&view, &options, &mut budget);
    assert!(text.contains("the export table is incomplete"));
    let events = report.events.expect("event report");
    assert_eq!(events.exports.state, TableState::Partial);
}

#[test]
fn precedence_uncertainty_guards_a_single_published_method() {
    let mut data = build();
    // The export names are unavailable, so the published association cannot be proven.
    patch_u32_rva(&mut data, EDATA_RVA + 24, 99);
    let (view, mut budget) = parse(&data);
    let options = DfmOptions {
        forms: Vec::new(),
        all: false,
        events: true,
        json: false,
        no_geometry: false,
    };
    let (text, report) = dfm(&view, &options, &mut budget);
    let partial = section(&text, 3, 4);
    assert!(partial.contains("? 0x"));
    assert!(partial.contains("TPartial.Run (published)"));
    assert!(
        !partial
            .lines()
            .any(|line| line.starts_with("    0x") && line.contains("(published)")),
        "published association was not guarded\n{partial}"
    );
    assert!(partial.contains("the export table is incomplete or an exported target was discarded"));
    let events = report.events.expect("event report");
    assert!(events.uncertain >= 1);
}

/// Two classes of one name with a method that has an escape character in its
/// name, which two exports of another class have too, one of them without code.
fn hostile() -> Vec<u8> {
    let mut text = Section::default();
    let codes = [(); 3].map(|()| {
        let va = text.va(TEXT_RVA);
        text.put(b"\xc3");
        va
    });
    for code in [codes[0], codes[1]] {
        let methods = method_table(&mut text, &[("R\u{1b}n", code)]);
        vmt(&mut text, "TTwin", 0, methods);
    }
    let exports = export_section(&[
        ("@U@TMix@R\u{1b}n$qqrv", codes[2]),
        ("@V@TMix@R\u{1b}n$qqrv", BASE + 0x7FFF_0000),
    ]);
    let forms = ["TTwin", "TMix", "TNone"]
        .map(|class| form(class, "F", vec![ident("OnRun", "R\u{1b}n")], Vec::new()));
    image(&text.body, &exports, &resource_section(&forms))
}

#[test]
fn a_method_name_of_the_file_is_escaped_in_every_line_of_an_event() {
    let options = DfmOptions {
        forms: Vec::new(),
        all: false,
        events: true,
        json: false,
        no_geometry: false,
    };
    // The export without code leaves every association unproven.
    let data = hostile();
    let (view, mut budget) = parse(&data);
    let said = dfm(&view, &options, &mut budget).0;
    assert!(!said.contains('\u{1b}'), "{said:?}");
    for part in [
        "TTwin.R\\x1bn (published)",
        "? @V@TMix@R\\x1bn$qqrv (exported,",
        "2 distinct targets for TTwin.r\\x1bn",
        "published association for TTwin.r\\x1bn",
        "so TNone.R\\x1bn is not proven",
    ] {
        assert!(said.contains(part), "{part} in {said}");
    }
}
