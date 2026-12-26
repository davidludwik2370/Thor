// Closed integer files. The byte grammar and program are checked against
// ThorScalar and ThorScalarNative during the Lean audit. Fall back on every
// noncanonical spelling, unknown binding, unsupported flag or extra byte.
use std::collections::BTreeSet;

fn word<'a>(input: &mut &'a [u8]) -> &'a [u8] {
    let size = input.iter().take_while(|b| b.is_ascii_alphanumeric() || **b == b'_').count();
    let (word, tail) = input.split_at(size);
    *input = tail;
    word
}

fn name(word: &[u8]) -> bool {
    const RESERVED: &[&[u8]] = &[
        b"import", b"foreign", b"package", b"typeid", b"when", b"where", b"if", b"else",
        b"for", b"switch", b"in", b"not_in", b"do", b"case", b"break", b"continue",
        b"fallthrough", b"defer", b"return", b"proc", b"struct", b"union", b"enum",
        b"bit_set", b"bit_field", b"map", b"dynamic", b"auto_cast", b"cast", b"transmute",
        b"distinct", b"using", b"context", b"or_else", b"or_return", b"or_break",
        b"or_continue", b"asm", b"matrix", b"or_panic", b"fn", b"int", b"main", b"init",
        b"true", b"false", b"nil", b"runtime", b"builtin", b"intrinsics", b"base", b"core",
    ];
    word.first().is_some_and(u8::is_ascii_alphabetic) && !RESERVED.contains(&word)
}

fn number(n: &[u8]) -> bool {
    !n.is_empty() && n.len() <= 9 && n.iter().all(u8::is_ascii_digit)
        && (n.len() == 1 || n[0] != b'0')
}

struct Step<'a> {
    id: &'a [u8],
    value: &'a [u8],
    op: u8,
}

struct File<'a> {
    pkg: &'a [u8],
    symbol: &'a [u8],
    param: &'a [u8],
    steps: Vec<Step<'a>>,
}

fn capture(raw: &[u8], library: bool) -> Option<File<'_>> {
    let mut input = raw.get(8..)?;
    let pkg = word(&mut input);
    input = input.get(if library { 11.. } else { 1.. })?;
    let symbol = word(&mut input);
    input = input.get(7..)?;
    let param = word(&mut input);
    input = input.get(16..)?;
    let mut steps = Vec::new();
    loop {
        input = input.get(4..)?;
        let id = word(&mut input);
        if input.first() == Some(&10) || id == b"return" {
            break;
        }
        input = input.get(4..)?;
        let value = word(&mut input);
        let op = *input.get(1)?;
        input = input.get(3..)?;
        word(&mut input);
        input = input.get(1..)?;
        steps.push(Step { id, value, op });
    }
    Some(File { pkg, symbol, param, steps })
}

fn admissible(file: &File<'_>, library: bool) -> bool {
    let package = if library { name(file.pkg) } else { file.pkg == b"main" };
    if !package || !name(file.symbol) || !name(file.param)
        || file.symbol == file.param || file.steps.is_empty()
    {
        return false;
    }
    let mut used = BTreeSet::from([file.param, file.symbol]);
    for step in &file.steps {
        if !name(step.id) || !number(step.value) || !matches!(step.op, b'*' | b'+' | b'-') {
            return false;
        }
        if !used.insert(step.id) {
            return false;
        }
    }
    true
}

fn text(file: &File<'_>, library: bool, odin: bool) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"package ");
    out.extend_from_slice(file.pkg);
    out.extend_from_slice(if library { b"\n@(export)\n" } else { b"\n" });
    out.extend_from_slice(file.symbol);
    out.extend_from_slice(if odin { b" :: proc(" } else { b" :: fn(" });
    out.extend_from_slice(file.param);
    out.extend_from_slice(b": int) -> int {\n");
    let mut prev = file.param;
    for step in &file.steps {
        out.extend_from_slice(b"    ");
        out.extend_from_slice(step.id);
        out.extend_from_slice(if odin { b" := " } else { b" :> " });
        out.extend_from_slice(step.value);
        out.extend_from_slice(&[32, step.op, 32]);
        out.extend_from_slice(prev);
        out.extend_from_slice(b"\n");
        prev = step.id;
    }
    out.extend_from_slice(if odin { b"    return " } else { b"    " });
    out.extend_from_slice(prev);
    out.extend_from_slice(if library { b"\n}\n" } else { b"\n}\nmain :: proc() {}\n" });
    out
}

pub(super) fn translate(raw: &[u8], library: bool) -> Option<Vec<u8>> {
    let file = capture(raw, library)?;
    if !admissible(&file, library) || text(&file, library, false) != raw {
        return None;
    }
    Some(text(&file, library, true))
}

#[path = "scalar_handoff.rs"]
pub(super) mod handoff;
