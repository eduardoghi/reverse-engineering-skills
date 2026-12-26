//! Operands that an instruction needs and doesn't have, by the grammar of the OpenHSP statement
//! handlers.

use std::fmt::{self, Display, Formatter};

use crate::mnemonics::Mnemonics;
use crate::tokens::{
    ARGUMENT, CLOSE, CMPCMD, COM_FINFO_OFFSET, DLLCTRL, DLLFUNC, DNUM, EXTSYSVAR, INTFUNC, INUM,
    LABEL, MARK, MODCMD, OMITTED, OPEN, OPEN_STRUCT, PROGCMD, STRING, STRUCT, SYSVAR, TYPES, Token,
    VAR, XLABEL,
};

/// A problem confined to one instruction, which the listing marks and continues past.
pub struct Problem {
    /// With `{}` where the offset in CS goes.
    text: &'static str,
    offset: u32,
}

impl Display for Problem {
    fn fmt(&self, out: &mut Formatter) -> fmt::Result {
        let (before, after) = self.text.split_once("{}").unwrap_or((self.text, ""));
        write!(out, "{before}{:#x}{after}", self.offset)
    }
}

type Check<T = ()> = Result<T, Problem>;

fn problem<T>(text: &'static str, token: &Token) -> Check<T> {
    Err(Problem {
        text,
        offset: token.offset,
    })
}

const INCOMPLETE: &str = "incomplete CS expression at instruction byte offset {}";
/// By the position of the operand. `required` has none after the fourth.
const MISSING: [&str; 4] = [
    "incomplete CS instruction at byte offset {} with missing operands (argument 1)",
    "incomplete CS instruction at byte offset {} with missing operands (argument 2)",
    "incomplete CS instruction at byte offset {} with missing operands (argument 3)",
    "incomplete CS instruction at byte offset {} with missing operands (argument 4)",
];

/// Required operand positions. Positions absent from a signature may use runtime defaults. See the
/// notices in hsp-opcodes.tsv.
fn required(name: &str) -> &'static [usize] {
    match name {
        "goto" | "gosub" | "break" | "repeat" | "continue" | "dim" | "sdim" | "foreach"
        | "delmod" | "mref" | "run" | "mcall" | "varprop" | "strexchange" | "onexit"
        | "onerror" | "onkey" | "onclick" | "oncmd" | "exist" | "delete" | "mkdir" | "chdir"
        | "memfile" | "poke" | "wpoke" | "lpoke" | "chdpm" | "memexpand" | "memset" | "notesel"
        | "noteadd" | "noteload" | "notesave" | "noteget" | "sortval" | "sortstr" | "sortnote"
        | "sortget" | "exec" | "mmload" | "mci" | "title" | "font" | "picload" | "bmpsave"
        | "getkey" | "input" | "mesbox" | "stick" | "celload" | "mmstat" | "newcom" | "delcom" => {
            &[0]
        }
        "foreach-check" | "dimtype" | "dup" | "newmod" | "newlab" | "dirlist" | "bload"
        | "bsave" | "bcopy" | "getstr" | "memcpy" | "split" | "setease" | "button" | "chkbox"
        | "cnvstow" | "axobj" | "winobj" | "comevarg" | "sarrayconv" | "cnvstoa" => &[0, 1],
        "dupptr" | "strrep" | "querycom" => &[0, 1, 2],
        "exgoto" => &[0, 3],
        "listbox" | "combox" => &[0, 2],
        "layerobj" => &[3],
        "comevent" => &[0, 1, 3],
        _ => &[],
    }
}

/// Checks one instruction, its first token and the ones up to the next instruction.
pub fn check(
    mnemonics: &Mnemonics,
    head: &Token,
    tokens: &[Token],
    successor: Option<&Token>,
) -> Check {
    let (kind, value) = (head.kind, head.value);
    if matches!(
        kind,
        MARK | STRING | DNUM | INUM | XLABEL | LABEL | EXTSYSVAR | INTFUNC | SYSVAR
    ) {
        return problem(
            "operand token used as an instruction at CS byte offset {}",
            head,
        );
    }
    if let Some(token) = tokens.iter().find(|token| token.kind == CMPCMD) {
        return problem("conditional used as an operand at CS byte offset {}", token);
    }
    let is_call = matches!(kind, MODCMD | DLLFUNC) || kind == DLLCTRL && value >= COM_FINFO_OFFSET;
    let is_assignment = matches!(kind, VAR | STRUCT);
    let opcode = mnemonics.get(kind, value);
    if !is_call && !is_assignment && opcode.is_none() {
        return Ok(());
    }
    let operands = top_level(head, tokens)?;
    if is_assignment {
        return check_assignment(head, tokens, &operands);
    }
    if kind == CMPCMD && value == 0 {
        check_first_expression(head, &operands)?;
        if successor.is_none() {
            let text = "incomplete CS conditional at byte offset {} with no next instruction";
            return problem(text, head);
        }
        return Ok(());
    }
    if kind == PROGCMD && value == 0x19 {
        let mode = operands.iter().position(Token::is_jump);
        let Some(selector) = mode.and_then(|mode| operands.get(..mode)) else {
            let text = "incomplete CS on instruction at byte offset {} without goto or gosub";
            return problem(text, head);
        };
        return check_first_expression(head, selector);
    }
    match opcode.and_then(|opcode| opcode.name) {
        None => Ok(()),
        // code_getlb takes a direct label without looking at the comma that may come before it.
        // The runtime fails on what follows the one of a gosub, when the subroutine returns.
        Some(name @ ("goto" | "gosub"))
            if starts_with_label(&operands) && (name == "goto" || operands.len() == 1) =>
        {
            Ok(())
        }
        Some("goto" | "gosub") => {
            // Without a direct label it reads a label-valued expression.
            check_first_expression(head, &operands)?;
            match &operands[..] {
                [only] if matches!(only.kind, INUM | DNUM | STRING) => problem(
                    "invalid CS jump operand at byte offset {} with a non-label literal",
                    only,
                ),
                _ => Ok(()),
            }
        }
        // The runtime takes the goto after `onclick :` for an operand.
        Some(name)
            if is_event(name) && tokens.is_empty() && successor.is_some_and(Token::is_jump) =>
        {
            Ok(())
        }
        Some(name) => check_required(head, name, &operands),
    }
}

fn is_event(name: &str) -> bool {
    matches!(name, "onexit" | "onerror" | "onkey" | "onclick" | "oncmd")
}

fn starts_with_label(operands: &[Token]) -> bool {
    operands.first().is_some_and(|first| first.kind == LABEL)
}

fn check_required(head: &Token, name: &str, mut operands: &[Token]) -> Check {
    let required = required(name);
    if required.is_empty() {
        return Ok(());
    }
    if let [first, rest @ ..] = operands
        && first.is_jump()
        && (is_event(name) || name == "button")
    {
        operands = rest;
    }
    if is_event(name) && starts_with_label(operands) {
        return Ok(());
    }
    // The compiler places the internal loop label or mcall receiver immediately before the first
    // comma-delimited operand.
    let is_unseparated = matches!(
        name,
        "break" | "repeat" | "continue" | "foreach" | "foreach-check" | "mcall"
    );
    let arguments = match operands.split_at_checked(1) {
        Some((first, rest)) if is_unseparated => [vec![first], split_arguments(rest)].concat(),
        _ => split_arguments(operands),
    };
    let argument = |position: &usize| arguments.get(*position).copied().unwrap_or_default();
    for (position, text) in MISSING.into_iter().enumerate() {
        if required.contains(&position) && is_omitted(argument(&position)) {
            return problem(text, head);
        }
    }
    required
        .iter()
        .try_for_each(|position| check_expression(head, argument(position)))
}

/// Keeps outer operands and opening marks while checking nested call and array delimiters.
fn top_level(head: &Token, tokens: &[Token]) -> Check<Vec<Token>> {
    let mut top = Vec::with_capacity(tokens.len());
    let mut depth = 0_usize;
    for token in tokens {
        if token.is_mark(CLOSE) {
            if depth == 0 {
                return problem("unmatched closing parenthesis at CS byte offset {}", token);
            }
            depth -= 1;
            continue;
        }
        if depth == 0 {
            top.push(*token);
        }
        if token.is_mark(OPEN) {
            depth += 1;
        }
    }
    if depth > 0 {
        let text = "incomplete CS instruction at byte offset {} with an open parenthesis";
        return problem(text, head);
    }
    Ok(top)
}

fn split_arguments(tokens: &[Token]) -> Vec<&[Token]> {
    let mut arguments: Vec<_> = tokens.chunk_by(|_, next| !next.has(ARGUMENT)).collect();
    if tokens.first().is_some_and(|first| first.has(ARGUMENT)) {
        // EXFLG_2 before the first token encodes an omitted first argument.
        arguments.insert(0, &[]);
    }
    arguments
}

fn is_omitted(argument: &[Token]) -> bool {
    argument.first().is_none_or(|first| first.is_mark(OMITTED))
}

/// Checks the first expression of an instruction, which can't come after an omitted argument.
fn check_first_expression(head: &Token, operands: &[Token]) -> Check {
    if operands.first().is_some_and(|first| first.has(ARGUMENT)) {
        return problem(INCOMPLETE, head);
    }
    check_expression(head, operands)
}

/// Checks the outer postfix stack of an expression whose grammar is known.
fn check_expression(head: &Token, operands: &[Token]) -> Check {
    if is_omitted(operands) {
        return problem(INCOMPLETE, head);
    }
    let mut depth = 0_usize;
    let mut structure_source = false;
    let mut call_needs_open = false;
    for token in operands {
        if call_needs_open && !token.is_mark(OPEN) {
            return problem("incomplete CS function operand at byte offset {}", token);
        }
        call_needs_open = false;
        if token.is_operator() {
            if depth < 2 {
                let text = "missing operand for a CS expression operator at byte offset {}";
                return problem(text, token);
            }
            depth -= 1;
        } else if token.is_mark(OPEN_STRUCT) {
            // The compiler follows this mark with the variable selecting the structure's source.
            structure_source = true;
        } else if token.kind == MARK {
            if token.value != OPEN {
                // Other marks have context-dependent meanings such as a default parameter.
                return Ok(());
            }
        } else if structure_source {
            if token.kind != VAR {
                return problem("invalid CS structure source at byte offset {}", token);
            }
            structure_source = false;
        } else {
            if usize::from(token.kind) >= TYPES.len() || token.kind == XLABEL {
                return Ok(());
            }
            depth += 1;
            call_needs_open = matches!(token.kind, INTFUNC | MODCMD | DLLFUNC);
        }
    }
    if depth != 1 || structure_source || call_needs_open {
        return problem(INCOMPLETE, head);
    }
    Ok(())
}

fn check_assignment(head: &Token, tokens: &[Token], operands: &[Token]) -> Check {
    if let [first, rest @ ..] = tokens
        && first.is_mark(OPEN)
    {
        // The parentheses match, since the caller went through them.
        let mut depth = 1_usize;
        let close = rest.iter().position(|token| {
            depth += usize::from(token.is_mark(OPEN));
            depth -= usize::from(token.is_mark(CLOSE));
            depth == 0
        });
        let indexes = close.and_then(|close| rest.get(..close));
        for argument in split_arguments(&top_level(head, indexes.unwrap_or_default())?) {
            if !is_omitted(argument) {
                check_expression(head, argument)?;
            }
        }
    }
    let Some(position) = operands.iter().position(Token::is_operator) else {
        return problem(
            "incomplete CS assignment at byte offset {} with no operator",
            head,
        );
    };
    let (_, value) = operands.split_at(position);
    match value {
        // With no value, the runtime uses the first two operators for increment and decrement.
        [operator] if operator.value < 2 => Ok(()),
        [_] | [] => problem(INCOMPLETE, head),
        [_, value @ ..] => split_arguments(value)
            .into_iter()
            .try_for_each(|argument| check_expression(head, argument)),
    }
}
