//! Borland name grammar (Agner Fog, calling conventions, section 8.2), with the forms measured in
//! Delphi 5 packages. `@Unit@Class@Member$[b<op>$][x|w]q[q<conv>]<params>`. Components split on
//! `@` outside `%...%` templates up to the first `$`, the return type is not coded, and `t<n>`
//! repeats the type of the n-th parameter of the same list.
//!
//! The parser charges the budget before it reads. It keeps the declared parameters in one vector,
//! and the parameters of a procedural type go above them only while that type is read.

use super::{CallConv, Marker, Mods, Param, Stop, Ty};
use crate::{Budget, Error};

/// Deepest nesting of array and procedural types below the declared list, which is depth 0.
pub const MAX_DEPTH: u32 = 7;
/// Longest parameter list, at any depth.
pub const MAX_PARAMS: usize = 64;
/// Length of the decorated names the linker cut. A name this long may have lost its tail.
pub const TRUNCATION_FLOOR: usize = 253;
/// Longest length prefix, in digits.
const MAX_LENGTH_DIGITS: usize = 5;

/// How the grammar ended.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Grammar {
    /// Every byte was read.
    Full,
    /// A token or the marker runs past the end of the name.
    EndOfName,
    /// A byte that no continuation could make valid.
    Invalid,
    /// No `$` outside a template.
    NoMarker,
    /// `$xp$`, RTTI.
    Rtti,
    /// The name does not start with `@`.
    Undecorated,
}

pub(super) struct Decoded {
    pub grammar: Grammar,
    pub components: u32,
    /// The component before the member is empty, as in `@System@@LStrAsg`.
    pub helper: bool,
    pub marker: Marker,
    pub const_method: bool,
    pub conv: Option<CallConv>,
    /// Declared parameters read in full, with `Loc::Unknown`.
    pub params: Vec<Param>,
}

enum Fail {
    End,
    Invalid,
    Bound,
    Budget(Error),
}

impl From<Error> for Fail {
    fn from(err: Error) -> Self {
        Self::Budget(err)
    }
}

/// What a decorated name has before its signature.
pub(crate) struct Head {
    /// Where the `$` of the marker is, `None` for a name of data.
    pub marker: Option<usize>,
    pub components: u32,
    /// The last two `@` between components, 0 without them.
    pub separators: (usize, usize),
}

/// Splits a name that starts with `@`, `None` when its templates do not hold together. The
/// arguments of a template can have other templates. The `%` that opens one comes after an `@`,
/// and any other closes the last one open.
pub(crate) fn head(name: &[u8]) -> Option<Head> {
    let mut depth = 0u32;
    let mut head = Head {
        marker: None,
        components: 1,
        separators: (0, 0),
    };
    for (index, pair) in name.windows(2).enumerate() {
        let index = index + 1;
        match pair {
            b"@%" => depth += 1,
            [_, b'%'] => depth = depth.checked_sub(1)?,
            [_, b'$'] if depth == 0 => {
                head.marker = Some(index);
                return Some(head);
            }
            [_, b'@'] if depth == 0 => {
                head.components = head.components.saturating_add(1);
                head.separators = (head.separators.1, index);
            }
            _ => {}
        }
    }
    (depth == 0).then_some(head)
}

pub(super) fn decode(name: &[u8], budget: &mut Budget) -> Result<Decoded, Stop> {
    // one unit per byte pays the component scan and every byte the parameters read
    budget.work(1 + name.len() as u64)?;
    let mut out = Decoded {
        grammar: Grammar::Undecorated,
        components: 0,
        helper: false,
        marker: Marker::Function,
        const_method: false,
        conv: None,
        params: Vec::new(),
    };
    if name.first() != Some(&b'@') {
        return Ok(out);
    }
    let Some(head) = head(name) else {
        out.grammar = Grammar::Invalid;
        return Ok(out);
    };
    let Some(dollar) = head.marker else {
        out.grammar = Grammar::NoMarker;
        return Ok(out);
    };
    out.components = head.components;
    out.helper = head.components >= 3 && head.separators.1 == head.separators.0 + 1;
    let rest = &name[dollar + 1..];
    let start = dollar + 1;
    match marker(rest) {
        Ok(None) => {
            out.grammar = Grammar::Rtti;
            return Ok(out);
        }
        Ok(Some((kind, skip))) => {
            out.marker = kind;
            let mut parser = Parser {
                name,
                pos: start + skip,
                budget,
                params: Vec::new(),
                top_done: 0,
            };
            let result = parser.signature(&mut out);
            let Parser {
                mut params,
                top_done,
                ..
            } = parser;
            match result {
                Ok(()) => out.grammar = Grammar::Full,
                Err(Fail::End) => {
                    params.truncate(top_done);
                    out.grammar = Grammar::EndOfName;
                }
                Err(Fail::Invalid) => {
                    params.clear();
                    out.grammar = Grammar::Invalid;
                }
                Err(Fail::Bound) => return Err(Stop::Bound),
                Err(Fail::Budget(err)) => return Err(Stop::Budget(err)),
            }
            out.params = params;
        }
        Err(Fail::End) => out.grammar = Grammar::EndOfName,
        Err(Fail::Invalid) => out.grammar = Grammar::Invalid,
        Err(Fail::Bound) => return Err(Stop::Bound),
        Err(Fail::Budget(err)) => return Err(Stop::Budget(err)),
    }
    Ok(out)
}

/// Reads the marker after the first `$`. `None` is RTTI, otherwise the kind and the bytes read.
fn marker(rest: &[u8]) -> Result<Option<(Marker, usize)>, Fail> {
    const RTTI: &[u8] = b"xp$";
    if rest.starts_with(RTTI) {
        return Ok(None);
    }
    if RTTI.starts_with(rest) {
        // empty, `x` or `xp`, which a cut may have taken from either form
        return Err(Fail::End);
    }
    if rest.first() == Some(&b'b') {
        let Some(end) = rest.iter().skip(1).position(|&byte| byte == b'$') else {
            return Err(Fail::End);
        };
        let kind = match &rest[1..end + 1] {
            b"ctr" => Marker::Constructor,
            b"dtr" => Marker::Destructor,
            _ => Marker::Operator,
        };
        return Ok(Some((kind, end + 2)));
    }
    Ok(Some((Marker::Function, 0)))
}

struct Parser<'n, 'b> {
    name: &'n [u8],
    pos: usize,
    budget: &'b mut Budget,
    params: Vec<Param>,
    /// Declared parameters read in full. Entries above belong to a procedural type being read.
    top_done: usize,
}

impl Parser<'_, '_> {
    fn peek(&self, offset: usize) -> Option<u8> {
        self.name.get(self.pos.checked_add(offset)?).copied()
    }

    fn signature(&mut self, out: &mut Decoded) -> Result<(), Fail> {
        while matches!(self.peek(0), Some(b'x' | b'w')) {
            out.const_method = true;
            self.pos += 1;
        }
        match self.peek(0) {
            None => return Err(Fail::End),
            Some(b'q') => self.pos += 1,
            Some(_) => return Err(Fail::Invalid),
        }
        // a cut right after `q` may have taken the convention letters
        let conv = match self.peek(0) {
            None => return Err(Fail::End),
            Some(b'q') => {
                let Some(letter) = self.peek(1) else {
                    return Err(Fail::End);
                };
                self.pos += 2;
                match letter {
                    b'r' => Some(CallConv::Register),
                    b's' => Some(CallConv::Stdcall),
                    _ => None,
                }
            }
            Some(_) => Some(CallConv::Cdecl),
        };
        let result = match self.peek(0) {
            // a list needs at least `v`
            None => Err(Fail::End),
            Some(b'v') if self.peek(1).is_none() => {
                self.pos += 1;
                Ok(())
            }
            Some(_) => self.list(0, true).map(|_| ()),
        };
        // the convention letters count only when a valid list follows them
        if result.is_ok() || self.top_done > 0 {
            out.conv = conv;
        }
        result
    }

    /// Reads a list up to the end of the name, or up to the `$` that closes a procedural type.
    /// Returns where the list starts in `params`.
    fn list(&mut self, depth: u32, top: bool) -> Result<usize, Fail> {
        let base = self.params.len();
        loop {
            match self.peek(0) {
                None if top => break,
                None => return Err(Fail::End),
                Some(b'$') if !top => break,
                Some(_) => {}
            }
            if self.params.len() - base >= MAX_PARAMS {
                return Err(Fail::Bound);
            }
            let param = self.one(depth, base, false)?;
            self.budget.push(&mut self.params, param)?;
            if top {
                self.top_done = self.params.len();
            }
        }
        Ok(base)
    }

    /// Reads one type. `scope` is where the list that `t<n>` refers to starts, and `result` says
    /// the type is the result of a procedural type, the only place a bare `v` may stand.
    fn one(&mut self, depth: u32, scope: usize, result: bool) -> Result<Param, Fail> {
        if depth > MAX_DEPTH {
            return Err(Fail::Bound);
        }
        self.budget.work(1)?;
        let mut mods = 0u8;
        // pointers before and after `y`
        let (mut outer_pointers, mut inner_pointers) = (0u8, 0u8);
        let byte = loop {
            let Some(byte) = self.peek(0) else {
                return Err(Fail::End);
            };
            if byte == b'p' {
                if mods & Mods::CLOSURE == 0 {
                    outer_pointers = outer_pointers.saturating_add(1);
                } else {
                    inner_pointers = inner_pointers.saturating_add(1);
                }
            }
            let bit = match byte {
                b'p' => Mods::POINTER,
                b'r' => Mods::REFERENCE,
                b'x' => Mods::CONST,
                b'u' => Mods::UNSIGNED,
                b'w' => Mods::VOLATILE,
                b'z' => Mods::SIGNED,
                b'y' => Mods::CLOSURE,
                b'n' => Mods::NEAR,
                _ => break byte,
            };
            mods |= bit;
            self.pos += 1;
        };
        // `y` marks a method pointer, so only a procedural type may follow it
        if mods & Mods::CLOSURE != 0 && byte != b'q' {
            return Err(Fail::Invalid);
        }
        // only `ynp`, with one pointer after `y` and none before it, is measured, so a pointer
        // to a method pointer or a repeated pointer is not read
        if mods & Mods::CLOSURE != 0 && (outer_pointers > 0 || inner_pointers > 1) {
            return Err(Fail::Invalid);
        }
        let mut pointers = outer_pointers.saturating_add(inner_pointers);
        let ty = match byte {
            b'0'..=b'9' => self.named()?,
            b't' => {
                let Some(index) = self.peek(1) else {
                    return Err(Fail::End);
                };
                let index = match index {
                    b'1'..=b'9' => usize::from(index - b'0'),
                    b'0' => 0,
                    b'a'..=b'z' | b'A'..=b'Z' => {
                        usize::from(index.to_ascii_lowercase() - b'a') + 10
                    }
                    _ => return Err(Fail::Invalid),
                };
                self.pos += 2;
                let Some(previous) = index
                    .checked_sub(1)
                    .and_then(|index| self.params[scope..].get(index))
                else {
                    return Err(Fail::Invalid);
                };
                mods |= previous.mods.bits;
                pointers = pointers.saturating_add(previous.mods.pointers);
                previous.ty
            }
            b'a' => {
                match self.peek(1) {
                    None => return Err(Fail::End),
                    Some(b'0'..=b'9') => {}
                    Some(_) => return Err(Fail::Invalid),
                }
                self.pos += 1;
                let mut len = 0u32;
                while let Some(digit @ b'0'..=b'9') = self.peek(0) {
                    len = len
                        .saturating_mul(10)
                        .saturating_add(u32::from(digit - b'0'));
                    self.pos += 1;
                }
                match self.peek(0) {
                    None => return Err(Fail::End),
                    Some(b'$') => self.pos += 1,
                    Some(_) => return Err(Fail::Invalid),
                }
                // the array keeps only its own modifiers, a pointer element is not a pointer array
                self.one(depth + 1, scope, false)?;
                Ty::Array { len }
            }
            b'q' => {
                self.pos += 1;
                if self.peek(0) == Some(b'q') {
                    if self.peek(1).is_none() {
                        return Err(Fail::End);
                    }
                    self.pos += 2;
                }
                let inner = if self.peek(0) == Some(b'v') && self.peek(1) == Some(b'$') {
                    self.pos += 1;
                    self.params.len()
                } else {
                    self.list(depth + 1, false)?
                };
                // `list` stops only at `$` here
                self.pos += 1;
                let count = self.params.len() - inner;
                self.one(depth + 1, inner, true)?;
                self.params.truncate(inner);
                Ty::Proc {
                    params: count as u16,
                }
            }
            // `v` alone is an empty list, and a void parameter needs a pointer or reference
            b'v' if !result && mods & (Mods::POINTER | Mods::REFERENCE) == 0 => {
                return Err(Fail::Invalid);
            }
            b'v' => {
                self.pos += 1;
                Ty::Void
            }
            b'e' => {
                self.pos += 1;
                Ty::Varargs
            }
            b'c' | b's' | b'i' | b'l' | b'j' | b'f' | b'd' | b'g' | b'b' | b'o' => {
                self.pos += 1;
                Ty::Prim(byte)
            }
            _ => return Err(Fail::Invalid),
        };
        Ok(Param {
            mods: Mods::new(mods, pointers),
            ty,
            loc: super::Loc::Unknown,
        })
    }

    fn named(&mut self) -> Result<Ty, Fail> {
        // no name is empty, and no length has a leading zero
        if self.peek(0) == Some(b'0') {
            return Err(Fail::Invalid);
        }
        let digits = self.pos;
        let mut len = 0usize;
        while let Some(digit @ b'0'..=b'9') = self.peek(0) {
            if self.pos - digits == MAX_LENGTH_DIGITS {
                return Err(Fail::Invalid);
            }
            len = len * 10 + usize::from(digit - b'0');
            self.pos += 1;
        }
        let start = self.pos;
        let end = start.checked_add(len).ok_or(Fail::Invalid)?;
        if end > self.name.len() {
            return Err(Fail::End);
        }
        self.pos = end;
        Ok(Ty::Named {
            start: u32::try_from(start).map_err(|_| Fail::Bound)?,
            len: len as u32,
        })
    }
}
