use crate::resources::Resources;
use crate::strings::{decode_cp1252, decode_utf16_raw};
use crate::symbols::{TableIssue, TableState};
use crate::unicode_printable::is_printable;
use crate::{Budget, Error, PeView, Result};

const DFM_SIGNATURE: &[u8; 4] = b"TPF0";
const RT_RCDATA: u32 = 10;
const MAX_DEPTH: usize = 64;
const FLAG_INHERITED: u8 = 1;
const FLAG_CHILD_POS: u8 = 2;
const FLAG_INLINE: u8 = 4;

pub const DFM_GEOMETRY: [&str; 11] = [
    "Left",
    "Top",
    "Width",
    "Height",
    "ClientWidth",
    "ClientHeight",
    "ExplicitLeft",
    "ExplicitTop",
    "ExplicitWidth",
    "ExplicitHeight",
    "DesignSize",
];

#[derive(Clone, Debug)]
pub struct DfmObject<'a> {
    pub flags: u8,
    pub child_pos: Option<DfmValue<'a>>,
    pub class: String,
    pub name: String,
    pub props: Vec<DfmProp<'a>>,
    pub children: Vec<DfmObject<'a>>,
}

#[derive(Clone, Debug)]
pub struct DfmProp<'a> {
    pub name: String,
    pub value: DfmValue<'a>,
}

#[derive(Clone, Debug)]
pub enum DfmValue<'a> {
    Int(i64),
    Float(f64),
    Str(String),
    Ident(String),
    Set(Vec<String>),
    List(Vec<DfmValue<'a>>),
    Collection(Vec<DfmItem<'a>>),
    Binary(&'a [u8]),
}

#[derive(Clone, Debug)]
pub struct DfmItem<'a> {
    pub index: Option<i64>,
    pub props: Vec<DfmProp<'a>>,
}

#[derive(Debug)]
pub struct DfmForm<'a> {
    pub resource: String,
    pub size: usize,
    pub object: Option<DfmObject<'a>>,
    pub error: Option<String>,
}

#[derive(Debug)]
pub struct DfmReport<'a> {
    pub forms: Vec<DfmForm<'a>>,
    pub resources: TableState,
    pub resource_issues: Vec<(TableIssue, u64)>,
}

enum ReadError {
    Dfm(String),
    Budget(Error),
}

impl From<Error> for ReadError {
    fn from(error: Error) -> Self {
        Self::Budget(error)
    }
}

type ReadResult<T> = std::result::Result<T, ReadError>;

pub fn read_forms<'a>(image: &PeView<'a>, budget: &mut Budget) -> Result<DfmReport<'a>> {
    let mut resources = Resources::parse(image, budget)?;
    let mut forms = Vec::new();
    for index in 0..resources.entries().len() {
        let entry = resources.entries()[index];
        if entry.type_id != RT_RCDATA {
            continue;
        }
        let name = match resources.name_units(image, &entry, budget)? {
            Some(units) => {
                budget.work(units.len() as u64)?;
                budget.reserve((units.len() as u64).saturating_mul(3))?;
                decode_utf16_raw(units)
            }
            None => match entry.name_id {
                Some(id) => id.to_string(),
                None => "None".to_owned(),
            },
        };
        let Some(body) = resources.data(image, &entry, budget)? else {
            continue;
        };
        if !body.starts_with(DFM_SIGNATURE) {
            continue;
        }
        let mut reader = DfmReader::new(body, budget);
        match reader.read_object(0) {
            Ok(object) => budget.push(
                &mut forms,
                DfmForm {
                    resource: name,
                    size: body.len(),
                    object: Some(object),
                    error: None,
                },
            )?,
            Err(ReadError::Dfm(error)) => budget.push(
                &mut forms,
                DfmForm {
                    resource: name,
                    size: body.len(),
                    object: None,
                    error: Some(error),
                },
            )?,
            Err(ReadError::Budget(error)) => return Err(error),
        }
    }
    let resources_state = resources.status().state();
    let resource_issues = resources.status().issues().collect::<Vec<_>>();
    Ok(DfmReport {
        forms,
        resources: resources_state,
        resource_issues,
    })
}

struct DfmReader<'a, 'b> {
    data: &'a [u8],
    pos: usize,
    budget: &'b mut Budget,
}

impl<'a, 'b> DfmReader<'a, 'b> {
    fn new(data: &'a [u8], budget: &'b mut Budget) -> Self {
        Self {
            data,
            pos: DFM_SIGNATURE.len(),
            budget,
        }
    }

    fn take(&mut self, bytes: usize) -> ReadResult<&'a [u8]> {
        let end = self
            .pos
            .checked_add(bytes)
            .ok_or_else(|| ReadError::Dfm(format!("truncated at byte {}", self.pos)))?;
        if end > self.data.len() {
            return Err(ReadError::Dfm(format!("truncated at byte {}", self.pos)));
        }
        self.budget.work(bytes as u64)?;
        let slice = &self.data[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn peek(&self) -> ReadResult<u8> {
        self.data
            .get(self.pos)
            .copied()
            .ok_or_else(|| ReadError::Dfm(format!("truncated at byte {}", self.pos)))
    }

    fn u8(&mut self) -> ReadResult<u8> {
        Ok(self.take(1)?[0])
    }

    fn i16(&mut self) -> ReadResult<i16> {
        let raw = self.take(2)?;
        Ok(i16::from_le_bytes([raw[0], raw[1]]))
    }

    fn i32(&mut self) -> ReadResult<i32> {
        let raw = self.take(4)?;
        Ok(i32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]))
    }

    fn i64(&mut self) -> ReadResult<i64> {
        let raw = self.take(8)?;
        Ok(i64::from_le_bytes([
            raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
        ]))
    }

    fn f32(&mut self) -> ReadResult<f32> {
        let raw = self.take(4)?;
        Ok(f32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]))
    }

    fn f64(&mut self) -> ReadResult<f64> {
        let raw = self.take(8)?;
        Ok(f64::from_le_bytes([
            raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
        ]))
    }

    fn short_string(&mut self) -> ReadResult<String> {
        let len = usize::from(self.u8()?);
        let raw = self.take(len)?;
        self.decode_cp1252(raw)
    }

    fn decode_cp1252(&mut self, raw: &[u8]) -> ReadResult<String> {
        self.budget.work(raw.len() as u64)?;
        self.budget.reserve(raw.len() as u64)?;
        Ok(decode_cp1252(raw))
    }

    fn decode_utf16(&mut self, raw: &[u8]) -> ReadResult<String> {
        self.budget.work(raw.len() as u64)?;
        self.budget.reserve((raw.len() as u64).saturating_mul(3))?;
        Ok(decode_utf16_raw(raw))
    }

    fn read_object(&mut self, depth: usize) -> ReadResult<DfmObject<'a>> {
        if depth > MAX_DEPTH {
            return Err(ReadError::Dfm(format!(
                "objects nested deeper than {MAX_DEPTH} at byte {}",
                self.pos
            )));
        }
        let mut flags = 0u8;
        let mut child_pos = None;
        if self.peek()? & 0xF0 == 0xF0 {
            flags = self.u8()? & 0x0F;
            if flags & FLAG_CHILD_POS != 0 {
                child_pos = Some(self.read_value(depth)?);
            }
        }
        let class = self.short_string()?;
        let name = self.short_string()?;
        let mut props = Vec::new();
        while self.peek()? != 0 {
            let prop_name = self.short_string()?;
            let value = self.read_value(depth)?;
            self.budget.push(
                &mut props,
                DfmProp {
                    name: prop_name,
                    value,
                },
            )?;
        }
        self.pos += 1;
        let mut children = Vec::new();
        while self.peek()? != 0 {
            let child = self.read_object(depth + 1)?;
            self.budget.push(&mut children, child)?;
        }
        self.pos += 1;
        Ok(DfmObject {
            flags,
            child_pos,
            class,
            name,
            props,
            children,
        })
    }

    fn read_value(&mut self, depth: usize) -> ReadResult<DfmValue<'a>> {
        if depth > MAX_DEPTH {
            return Err(ReadError::Dfm(format!(
                "values nested deeper than {MAX_DEPTH} at byte {}",
                self.pos
            )));
        }
        let at = self.pos;
        let kind = self.u8()?;
        match kind {
            1 => {
                let mut items = Vec::new();
                while self.peek()? != 0 {
                    let value = self.read_value(depth + 1)?;
                    self.budget.push(&mut items, value)?;
                }
                self.pos += 1;
                Ok(DfmValue::List(items))
            }
            2 => Ok(DfmValue::Int(i64::from(self.u8()? as i8))),
            3 => Ok(DfmValue::Int(i64::from(self.i16()?))),
            4 => Ok(DfmValue::Int(i64::from(self.i32()?))),
            19 => Ok(DfmValue::Int(self.i64()?)),
            5 => {
                let raw = self.take(10)?;
                Ok(DfmValue::Float(extended_to_float([
                    raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7], raw[8], raw[9],
                ])))
            }
            6 => Ok(DfmValue::Str(self.short_string()?)),
            7 => Ok(DfmValue::Ident(self.short_string()?)),
            8 => Ok(DfmValue::Ident("False".to_owned())),
            9 => Ok(DfmValue::Ident("True".to_owned())),
            10 => {
                let len = self.i32()?;
                if len < 0 {
                    return Err(ReadError::Dfm(format!("truncated at byte {}", self.pos)));
                }
                Ok(DfmValue::Binary(self.take(len as usize)?))
            }
            11 => {
                let mut names = Vec::new();
                while self.peek()? != 0 {
                    let name = self.short_string()?;
                    self.budget.push(&mut names, name)?;
                }
                self.pos += 1;
                Ok(DfmValue::Set(names))
            }
            12 => {
                let len = self.i32()?;
                if len < 0 {
                    return Err(ReadError::Dfm(format!("truncated at byte {}", self.pos)));
                }
                let raw = self.take(len as usize)?;
                Ok(DfmValue::Str(self.decode_cp1252(raw)?))
            }
            13 => Ok(DfmValue::Ident("nil".to_owned())),
            14 => {
                let mut items = Vec::new();
                while self.peek()? != 0 {
                    let index = if matches!(self.peek()?, 2..=4) {
                        match self.read_value(depth + 1)? {
                            DfmValue::Int(value) => Some(value),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if self.u8()? != 1 {
                        return Err(ReadError::Dfm(format!(
                            "collection item without a property list at byte {}",
                            self.pos - 1
                        )));
                    }
                    let mut props = Vec::new();
                    while self.peek()? != 0 {
                        let prop_name = self.short_string()?;
                        let value = self.read_value(depth + 1)?;
                        self.budget.push(
                            &mut props,
                            DfmProp {
                                name: prop_name,
                                value,
                            },
                        )?;
                    }
                    self.pos += 1;
                    self.budget.push(&mut items, DfmItem { index, props })?;
                }
                self.pos += 1;
                Ok(DfmValue::Collection(items))
            }
            15 => Ok(DfmValue::Float(f64::from(self.f32()?))),
            16 => Ok(DfmValue::Float(self.i64()? as f64 / 10000.0)),
            17 | 21 => Ok(DfmValue::Float(self.f64()?)),
            18 => {
                let len = self.i32()?;
                if len < 0 {
                    return Err(ReadError::Dfm(format!("truncated at byte {}", self.pos)));
                }
                let bytes = (len as usize)
                    .checked_mul(2)
                    .ok_or_else(|| ReadError::Dfm(format!("truncated at byte {}", self.pos)))?;
                let raw = self.take(bytes)?;
                Ok(DfmValue::Str(self.decode_utf16(raw)?))
            }
            20 => {
                let len = self.i32()?;
                if len < 0 {
                    return Err(ReadError::Dfm(format!("truncated at byte {}", self.pos)));
                }
                let raw = self.take(len as usize)?;
                self.budget.work(raw.len() as u64)?;
                self.budget.reserve((raw.len() as u64).saturating_mul(3))?;
                Ok(DfmValue::Str(String::from_utf8_lossy(raw).into_owned()))
            }
            _ => Err(ReadError::Dfm(format!(
                "unknown value type {kind} at byte {at}"
            ))),
        }
    }
}

pub fn extended_to_float(raw: [u8; 10]) -> f64 {
    let mut mantissa_bytes = [0u8; 8];
    mantissa_bytes.copy_from_slice(&raw[..8]);
    let mantissa = u64::from_le_bytes(mantissa_bytes);
    let exponent = u16::from_le_bytes([raw[8], raw[9]]);
    let sign = if exponent & 0x8000 != 0 { -1.0 } else { 1.0 };
    let exponent = exponent & 0x7fff;
    if exponent == 0x7fff {
        // The explicit integer bit does not make an all-ones exponent a NaN.
        // Only a nonzero fraction does.
        let fraction = mantissa & !(1u64 << 63);
        return if fraction == 0 {
            sign * f64::INFINITY
        } else {
            f64::NAN
        };
    }
    let value = (mantissa as f64) * 2f64.powi(i32::from(exponent) - 16446);
    sign * value
}

pub fn python_float_repr(value: f64) -> String {
    if value.is_nan() {
        return "nan".to_owned();
    }
    if value.is_infinite() {
        return if value.is_sign_negative() {
            "-inf".to_owned()
        } else {
            "inf".to_owned()
        };
    }
    let text = format!("{value:?}");
    let Some((mantissa, exponent)) = text.split_once('e') else {
        return text;
    };
    let (sign, digits) = match exponent.as_bytes().first() {
        Some(b'+') | Some(b'-') => (&exponent[..1], &exponent[1..]),
        _ => ("+", exponent),
    };
    let digits = if digits.len() < 2 {
        format!("0{digits}")
    } else {
        digits.to_owned()
    };
    format!("{mantissa}e{sign}{digits}")
}

fn valid_ident(name: &str, budget: &mut Budget) -> Result<String> {
    let capacity = name.len().saturating_mul(6);
    budget.work(name.len() as u64)?;
    budget.reserve(capacity as u64)?;
    let mut out = String::with_capacity(capacity);
    for c in name.chars() {
        if (' '..='~').contains(&c) {
            out.push(c);
        } else {
            out.push_str(&format!("\\x{:02x}", u32::from(c)));
        }
    }
    Ok(out)
}

fn dfm_quote(text: &str, budget: &mut Budget) -> Result<String> {
    let capacity = text.len().saturating_mul(12).saturating_add(2);
    budget.work(text.len() as u64)?;
    budget.reserve(capacity as u64)?;
    let mut out = String::with_capacity(capacity);
    let mut quoted = false;
    for c in text.chars() {
        if is_printable(c) {
            if !quoted {
                out.push('\'');
                quoted = true;
            }
            if c == '\'' {
                out.push_str("''");
            } else {
                out.push(c);
            }
        } else {
            if quoted {
                out.push('\'');
                quoted = false;
            }
            out.push_str(&format!("#{}", u32::from(c)));
        }
    }
    if quoted {
        out.push('\'');
    }
    if out.is_empty() {
        Ok("''".to_owned())
    } else {
        Ok(out)
    }
}

fn format_line(
    budget: &mut Budget,
    capacity: usize,
    build: impl FnOnce() -> String,
) -> Result<String> {
    budget.work(capacity as u64)?;
    budget.reserve(capacity as u64)?;
    Ok(build())
}

fn push_line(lines: &mut Vec<String>, line: String, budget: &mut Budget) -> Result<()> {
    budget.work(line.len() as u64)?;
    budget.push(lines, line)
}

pub fn event_count(object: &DfmObject<'_>, budget: &mut Budget) -> Result<usize> {
    let mut count = 0usize;
    count += event_props_count(&object.props, budget)?;
    for child in &object.children {
        count += event_count(child, budget)?;
    }
    Ok(count)
}

fn event_props_count(props: &[DfmProp<'_>], budget: &mut Budget) -> Result<usize> {
    let mut count = 0usize;
    for prop in props {
        budget.work(1)?;
        if prop.name.starts_with("On")
            && matches!(&prop.value, DfmValue::Ident(value) if value != "nil")
        {
            count += 1;
        }
        if let DfmValue::Collection(items) = &prop.value {
            for item in items {
                count += event_props_count(&item.props, budget)?;
            }
        }
    }
    Ok(count)
}

pub fn list_line(form: &DfmForm<'_>, budget: &mut Budget) -> Result<String> {
    match &form.object {
        Some(object) => {
            let events = event_count(object, budget)?;
            let resource = valid_ident(&form.resource, budget)?;
            let name = valid_ident(&object.name, budget)?;
            let class = valid_ident(&object.class, budget)?;
            let capacity = resource
                .len()
                .saturating_add(name.len())
                .saturating_add(class.len())
                .saturating_add(80);
            format_line(budget, capacity, || {
                format!(
                    "{resource}  {name}: {class}  {} bytes  {events} events",
                    form.size
                )
            })
        }
        None => {
            let error = form.error.as_deref().unwrap_or("");
            let resource = valid_ident(&form.resource, budget)?;
            let capacity = resource
                .len()
                .saturating_add(error.len())
                .saturating_add(48);
            format_line(budget, capacity, || {
                format!("{resource}  {} bytes  unreadable: {error}", form.size)
            })
        }
    }
}

pub fn text_lines<'a>(
    form: &DfmForm<'a>,
    skip_geometry: bool,
    budget: &mut Budget,
) -> Result<Vec<String>> {
    match &form.object {
        Some(object) => object_lines(object, 0, skip_geometry, budget),
        None => {
            let mut lines = Vec::new();
            let error = form.error.as_deref().unwrap_or("");
            let resource = valid_ident(&form.resource, budget)?;
            let line = format_line(budget, resource.len() + error.len() + 32, || {
                format!("{resource}: unreadable: {error}")
            })?;
            push_line(&mut lines, line, budget)?;
            Ok(lines)
        }
    }
}

fn object_lines<'a>(
    object: &DfmObject<'a>,
    indent: usize,
    skip_geometry: bool,
    budget: &mut Budget,
) -> Result<Vec<String>> {
    let pad = "  ".repeat(indent);
    let keyword = if object.flags & FLAG_INLINE != 0 {
        "inline"
    } else if object.flags & FLAG_INHERITED != 0 {
        "inherited"
    } else {
        "object"
    };
    let position = match &object.child_pos {
        Some(value) => format!(" [{}]", value_str(value)),
        None => String::new(),
    };
    let name = valid_ident(&object.name, budget)?;
    let class = valid_ident(&object.class, budget)?;
    let capacity = pad
        .len()
        .saturating_add(keyword.len())
        .saturating_add(name.len())
        .saturating_add(class.len())
        .saturating_add(position.len())
        .saturating_add(8);
    let mut lines = Vec::new();
    let line = format_line(budget, capacity, || {
        format!("{pad}{keyword} {name}: {class}{position}")
    })?;
    push_line(&mut lines, line, budget)?;
    lines.extend(props_lines(
        &object.props,
        indent + 1,
        skip_geometry,
        budget,
    )?);
    for child in &object.children {
        lines.extend(object_lines(child, indent + 1, skip_geometry, budget)?);
    }
    let line = format_line(budget, pad.len() + 4, || format!("{pad}end"))?;
    push_line(&mut lines, line, budget)?;
    Ok(lines)
}

fn props_lines<'a>(
    props: &[DfmProp<'a>],
    indent: usize,
    skip_geometry: bool,
    budget: &mut Budget,
) -> Result<Vec<String>> {
    let mut lines = Vec::new();
    let pad = "  ".repeat(indent);
    for prop in props {
        if skip_geometry && DFM_GEOMETRY.contains(&prop.name.as_str()) {
            continue;
        }
        let mut value = value_lines(&prop.value, indent, skip_geometry, budget)?;
        let first = value.remove(0);
        let name = valid_ident(&prop.name, budget)?;
        let line = format_line(budget, pad.len() + name.len() + first.len() + 8, || {
            format!("{pad}{name} = {first}")
        })?;
        push_line(&mut lines, line, budget)?;
        for line in value {
            push_line(&mut lines, line, budget)?;
        }
    }
    Ok(lines)
}

fn value_lines<'a>(
    value: &DfmValue<'a>,
    indent: usize,
    skip_geometry: bool,
    budget: &mut Budget,
) -> Result<Vec<String>> {
    let mut lines = Vec::new();
    match value {
        DfmValue::Int(value) => {
            push_line(
                &mut lines,
                format_line(budget, 24, || value.to_string())?,
                budget,
            )?;
        }
        DfmValue::Float(value) => {
            let value = *value;
            push_line(
                &mut lines,
                format_line(budget, 32, || python_float_repr(value))?,
                budget,
            )?;
        }
        DfmValue::Str(text) => {
            let quoted = dfm_quote(text, budget)?;
            push_line(&mut lines, quoted, budget)?;
        }
        DfmValue::Ident(text) => {
            let rendered = valid_ident(text, budget)?;
            push_line(&mut lines, rendered, budget)?;
        }
        DfmValue::Set(names) => {
            let capacity = names.iter().fold(2usize, |total, name| {
                total.saturating_add(name.len().saturating_mul(6).saturating_add(2))
            });
            budget.work(names.len() as u64)?;
            budget.reserve(capacity as u64)?;
            let mut rendered = String::with_capacity(capacity);
            rendered.push('[');
            for (index, name) in names.iter().enumerate() {
                if index != 0 {
                    rendered.push_str(", ");
                }
                let safe = valid_ident(name, budget)?;
                rendered.push_str(&safe);
            }
            rendered.push(']');
            push_line(&mut lines, rendered, budget)?;
        }
        DfmValue::Binary(bytes) => {
            let rendered = format!("{{{} bytes of binary data}}", bytes.len());
            push_line(
                &mut lines,
                format_line(budget, rendered.len(), || rendered)?,
                budget,
            )?;
        }
        DfmValue::List(items) => {
            let pad = "  ".repeat(indent);
            push_line(
                &mut lines,
                format_line(budget, 1, || "(".to_owned())?,
                budget,
            )?;
            for item in items {
                let mut sub = value_lines(item, indent + 1, skip_geometry, budget)?;
                let first = sub.remove(0);
                let line = format_line(budget, pad.len() + first.len() + 4, || {
                    format!("{pad}  {first}")
                })?;
                push_line(&mut lines, line, budget)?;
                for line in sub {
                    push_line(&mut lines, line, budget)?;
                }
            }
            if let Some(last) = lines.last_mut() {
                last.push(')');
            }
        }
        DfmValue::Collection(items) => {
            let pad = "  ".repeat(indent);
            push_line(
                &mut lines,
                format_line(budget, 1, || "<".to_owned())?,
                budget,
            )?;
            for item in items {
                let suffix = item
                    .index
                    .map(|index| format!(" [{index}]"))
                    .unwrap_or_default();
                budget.work(suffix.len() as u64)?;
                let line = format_line(budget, pad.len() + suffix.len() + 8, || {
                    format!("{pad}  item{suffix}")
                })?;
                push_line(&mut lines, line, budget)?;
                lines.extend(props_lines(&item.props, indent + 2, skip_geometry, budget)?);
                let line = format_line(budget, pad.len() + 6, || format!("{pad}  end"))?;
                push_line(&mut lines, line, budget)?;
            }
            if let Some(last) = lines.last_mut() {
                last.push('>');
            }
        }
    }
    Ok(lines)
}

fn value_str(value: &DfmValue<'_>) -> String {
    match value {
        DfmValue::Int(value) => value.to_string(),
        DfmValue::Float(value) => python_float_repr(*value),
        DfmValue::Str(text) => text.clone(),
        DfmValue::Ident(text) => text.clone(),
        _ => String::new(),
    }
}

pub fn json_form<'a>(
    form: &DfmForm<'a>,
    skip_geometry: bool,
    budget: &mut Budget,
) -> Result<String> {
    let mut out = String::new();
    budget.reserve(form.resource.len().saturating_add(160) as u64)?;
    out.push_str("{\"resource\":");
    push_json_string(&mut out, &form.resource, budget)?;
    match &form.object {
        Some(object) => {
            out.push(',');
            json_object_fields(&mut out, object, skip_geometry, budget)?;
        }
        None => {
            out.push_str(",\"error\":");
            push_json_string(&mut out, form.error.as_deref().unwrap_or(""), budget)?;
        }
    }
    out.push('}');
    Ok(out)
}

fn json_object_fields<'a>(
    out: &mut String,
    object: &DfmObject<'a>,
    skip_geometry: bool,
    budget: &mut Budget,
) -> Result<()> {
    out.push_str("\"name\":");
    push_json_string(out, &object.name, budget)?;
    out.push_str(",\"class\":");
    push_json_string(out, &object.class, budget)?;
    let kind = if object.flags & FLAG_INLINE != 0 {
        "inline"
    } else if object.flags & FLAG_INHERITED != 0 {
        "inherited"
    } else {
        "object"
    };
    out.push_str(",\"kind\":");
    push_json_string(out, kind, budget)?;
    out.push_str(",\"props\":");
    json_props(out, &object.props, skip_geometry, budget)?;
    out.push_str(",\"children\":[");
    for (index, child) in object.children.iter().enumerate() {
        if index != 0 {
            out.push(',');
        }
        out.push('{');
        json_object_fields(out, child, skip_geometry, budget)?;
        out.push('}');
    }
    out.push(']');
    Ok(())
}

fn json_props<'a>(
    out: &mut String,
    props: &[DfmProp<'a>],
    skip_geometry: bool,
    budget: &mut Budget,
) -> Result<()> {
    let mut kept: Vec<(&str, &DfmValue<'a>)> = Vec::new();
    for prop in props {
        if skip_geometry && DFM_GEOMETRY.contains(&prop.name.as_str()) {
            continue;
        }
        budget.work(1)?;
        if let Some(existing) = kept.iter_mut().find(|(name, _)| *name == prop.name) {
            existing.1 = &prop.value;
        } else {
            budget.push(&mut kept, (prop.name.as_str(), &prop.value))?;
        }
    }
    out.push('{');
    for (index, (name, value)) in kept.iter().enumerate() {
        if index != 0 {
            out.push(',');
        }
        push_json_string(out, name, budget)?;
        out.push(':');
        json_value(out, value, skip_geometry, budget)?;
    }
    out.push('}');
    Ok(())
}

fn json_value<'a>(
    out: &mut String,
    value: &DfmValue<'a>,
    skip_geometry: bool,
    budget: &mut Budget,
) -> Result<()> {
    match value {
        DfmValue::Int(value) => out.push_str(&value.to_string()),
        DfmValue::Float(value) => {
            if value.is_finite() {
                out.push_str(&python_float_repr(*value));
            } else {
                push_json_string(out, &python_float_repr(*value), budget)?;
            }
        }
        DfmValue::Str(text) | DfmValue::Ident(text) => push_json_string(out, text, budget)?,
        DfmValue::Set(names) => {
            out.push('[');
            for (index, name) in names.iter().enumerate() {
                if index != 0 {
                    out.push(',');
                }
                push_json_string(out, name, budget)?;
            }
            out.push(']');
        }
        DfmValue::List(items) => {
            out.push('[');
            for (index, item) in items.iter().enumerate() {
                if index != 0 {
                    out.push(',');
                }
                json_value(out, item, skip_geometry, budget)?;
            }
            out.push(']');
        }
        DfmValue::Collection(items) => {
            out.push('[');
            for (index, item) in items.iter().enumerate() {
                if index != 0 {
                    out.push(',');
                }
                out.push_str("{\"index\":");
                match item.index {
                    Some(index) => out.push_str(&index.to_string()),
                    None => out.push_str("null"),
                }
                out.push_str(",\"props\":");
                json_props(out, &item.props, skip_geometry, budget)?;
                out.push('}');
            }
            out.push(']');
        }
        DfmValue::Binary(bytes) => {
            out.push_str("{\"binary\":");
            out.push_str(&bytes.len().to_string());
            out.push('}');
        }
    }
    Ok(())
}

fn push_json_string(out: &mut String, text: &str, budget: &mut Budget) -> Result<()> {
    budget.work(text.len() as u64)?;
    budget.reserve((text.len() as u64).saturating_mul(6))?;
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (' '..='~').contains(&c) => out.push(c),
            c if u32::from(c) <= 0xffff => {
                out.push_str(&format!("\\u{:04x}", u32::from(c)));
            }
            c => {
                let code = u32::from(c) - 0x10000;
                let high = 0xd800 + (code >> 10);
                let low = 0xdc00 + (code & 0x3ff);
                out.push_str(&format!("\\u{high:04x}\\u{low:04x}"));
            }
        }
    }
    out.push('"');
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn value(bytes: &[u8]) -> std::result::Result<DfmValue<'static>, String> {
        let mut data = DFM_SIGNATURE.to_vec();
        data.extend_from_slice(bytes);
        let leaked: &'static [u8] = Box::leak(data.into_boxed_slice());
        let mut budget = Budget::default();
        let mut reader = DfmReader::new(leaked, &mut budget);
        reader.read_value(0).map_err(|error| match error {
            ReadError::Dfm(message) => message,
            ReadError::Budget(error) => error.to_string(),
        })
    }

    fn extended(mantissa: u64, exponent: u16) -> [u8; 10] {
        let mut raw = [0u8; 10];
        raw[..8].copy_from_slice(&mantissa.to_le_bytes());
        raw[8..].copy_from_slice(&exponent.to_le_bytes());
        raw
    }

    #[test]
    fn extended_handles_zero_infinity_nan_and_invalid_values() {
        let one = extended(1u64 << 63, 16383);
        assert_eq!(extended_to_float(one), 1.0);
        let half = extended(1u64 << 63, 16382);
        assert_eq!(extended_to_float(half), 0.5);
        let negative_zero = extended(0, 0x8000);
        assert!(extended_to_float(negative_zero).is_sign_negative());
        let positive_infinity = extended(1u64 << 63, 0x7fff);
        assert_eq!(extended_to_float(positive_infinity), f64::INFINITY);
        let negative_infinity = extended(1u64 << 63, 0xffff);
        assert_eq!(extended_to_float(negative_infinity), f64::NEG_INFINITY);
        let nan = extended((1u64 << 63) | 1, 0x7fff);
        assert!(extended_to_float(nan).is_nan());
        let pseudo_nan = extended(1, 0x7fff);
        assert!(extended_to_float(pseudo_nan).is_nan());
    }

    #[test]
    fn python_float_repr_normalizes_exponents() {
        assert_eq!(python_float_repr(1.0), "1.0");
        assert_eq!(python_float_repr(1.5), "1.5");
        assert_eq!(python_float_repr(1e20), "1e+20");
        assert_eq!(python_float_repr(1e-5), "1e-05");
        assert_eq!(python_float_repr(-0.0), "-0.0");
        assert_eq!(python_float_repr(f64::INFINITY), "inf");
        assert_eq!(python_float_repr(f64::NEG_INFINITY), "-inf");
        assert_eq!(python_float_repr(f64::NAN), "nan");
    }

    #[test]
    fn reads_integer_float_string_and_binary_values() {
        assert!(matches!(value(&[2, 0xff]), Ok(DfmValue::Int(-1))));
        assert!(matches!(value(&[3, 0xff, 0xff]), Ok(DfmValue::Int(-1))));
        assert!(matches!(
            value(&[4, 0xff, 0xff, 0xff, 0xff]),
            Ok(DfmValue::Int(-1))
        ));
        assert!(
            matches!(value(&[15, 0, 0, 0x80, 0x3f]), Ok(DfmValue::Float(v)) if (v - 1.0).abs() < 1e-12)
        );
        assert!(
            matches!(value(&[16, 0x10, 0x27, 0, 0, 0, 0, 0, 0]), Ok(DfmValue::Float(v)) if v == 1.0)
        );
        assert!(matches!(value(&[8]), Ok(DfmValue::Ident(v)) if v == "False"));
        assert!(matches!(value(&[7, 3, b'n', b'i', b'l']), Ok(DfmValue::Ident(v)) if v == "nil"));
        assert!(
            matches!(value(&[12, 2, 0, 0, 0, b'A', 0x96]), Ok(DfmValue::Str(v)) if v == "A\u{2013}")
        );
        assert!(
            matches!(value(&[10, 2, 0, 0, 0, 0xaa, 0xbb]), Ok(DfmValue::Binary(v)) if v == [0xaa, 0xbb])
        );
    }

    #[test]
    fn reads_sets_lists_and_collections() {
        let set = value(&[11, 1, b'a', 0]).unwrap();
        assert!(matches!(set, DfmValue::Set(names) if names == ["a"]));
        let list = value(&[1, 2, 3, 0]).unwrap();
        assert!(matches!(list, DfmValue::List(items) if items.len() == 1));
        let collection = value(&[14, 2, 1, 1, 1, b'T', 12, 1, 0, 0, 0, b'X', 0, 0]).unwrap();
        let DfmValue::Collection(items) = collection else {
            panic!("expected collection")
        };
        assert_eq!(items.len(), 1);
        assert_eq!(items[0].index, Some(1));
        assert_eq!(items[0].props.len(), 1);
        assert_eq!(items[0].props[0].name, "T");
    }

    #[test]
    fn rejects_unknown_types_truncation_and_excess_depth() {
        let unknown = value(&[99]);
        assert!(unknown.unwrap_err().contains("unknown value type 99"));
        let truncated = value(&[7, 5, b'a']);
        assert!(truncated.unwrap_err().contains("truncated"));
        let mut data = DFM_SIGNATURE.to_vec();
        data.extend_from_slice(&[7, 1, b'x']);
        let mut budget = Budget::default();
        let mut reader = DfmReader::new(&data, &mut budget);
        assert!(reader.read_value(MAX_DEPTH + 1).is_err());
        assert!(reader.read_object(MAX_DEPTH + 1).is_err());
    }
}

#[cfg(test)]
mod serializer_tests {
    use super::*;

    fn sample_object() -> DfmObject<'static> {
        let binary: &'static [u8] = &[1, 2, 3];
        DfmObject {
            flags: 0,
            child_pos: Some(DfmValue::Int(2)),
            class: "TForm".to_owned(),
            name: "Form1".to_owned(),
            props: vec![
                DfmProp {
                    name: "Left".to_owned(),
                    value: DfmValue::Int(8),
                },
                DfmProp {
                    name: "Caption".to_owned(),
                    value: DfmValue::Str("a'b".to_owned()),
                },
                DfmProp {
                    name: "Flag".to_owned(),
                    value: DfmValue::Ident("True".to_owned()),
                },
                DfmProp {
                    name: "Big".to_owned(),
                    value: DfmValue::Float(1e20),
                },
                DfmProp {
                    name: "NegativeZero".to_owned(),
                    value: DfmValue::Float(-0.0),
                },
                DfmProp {
                    name: "Infinity".to_owned(),
                    value: DfmValue::Float(f64::INFINITY),
                },
                DfmProp {
                    name: "Names".to_owned(),
                    value: DfmValue::Set(vec!["a".to_owned(), "b".to_owned()]),
                },
                DfmProp {
                    name: "Blob".to_owned(),
                    value: DfmValue::Binary(binary),
                },
                DfmProp {
                    name: "Items".to_owned(),
                    value: DfmValue::Collection(vec![DfmItem {
                        index: None,
                        props: vec![DfmProp {
                            name: "Title".to_owned(),
                            value: DfmValue::Str("Customer".to_owned()),
                        }],
                    }]),
                },
            ],
            children: vec![],
        }
    }

    #[test]
    fn text_serializer_matches_dfm_layout() {
        let form = DfmForm {
            resource: "FORM1".to_owned(),
            size: 10,
            object: Some(sample_object()),
            error: None,
        };
        let mut budget = Budget::default();
        let lines = text_lines(&form, true, &mut budget).unwrap();
        let text = lines.join("\n");
        assert!(text.starts_with("object Form1: TForm [2]\n"));
        assert!(text.contains("  Caption = 'a''b'"));
        assert!(text.contains("  Flag = True"));
        assert!(text.contains("  Big = 1e+20"));
        assert!(text.contains("  NegativeZero = -0.0"));
        assert!(text.contains("  Infinity = inf"));
        assert!(text.contains("  Names = [a, b]"));
        assert!(text.contains("  Blob = {3 bytes of binary data}"));
        assert!(text.contains("  Items = <\n    item\n      Title = 'Customer'\n    end>"));
        assert!(!text.contains("Left ="));
    }

    #[test]
    fn json_serializer_keeps_types_and_nonfinite_strings() {
        let form = DfmForm {
            resource: "FORM1".to_owned(),
            size: 10,
            object: Some(sample_object()),
            error: None,
        };
        let mut budget = Budget::default();
        let json = json_form(&form, true, &mut budget).unwrap();
        assert!(!json.contains("\"Left\""));
        assert!(json.contains("\"Big\":1e+20"));
        assert!(json.contains("\"NegativeZero\":-0.0"));
        assert!(json.contains("\"Infinity\":\"inf\""));
        assert!(json.contains("\"Names\":[\"a\",\"b\"]"));
        assert!(json.contains("\"Blob\":{\"binary\":3}"));
        assert!(json.contains("\"Items\":[{\"index\":null,\"props\":{\"Title\":\"Customer\"}}]"));
    }
}
