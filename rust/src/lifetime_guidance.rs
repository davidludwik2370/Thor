//! Explain a missing contract without making it a premise of the proof.
//! Only inspect the reported operation and its direct signature/body. These
//! are suggestions to check, never edits, and never affect the verdict.
use super::*;
use crate::ast::Source;

fn single(s: &Source, node: NodeId, role: &str) -> Option<NodeId> {
    match s.group(node, role) {
        [id] => Some(*id),
        _ => None,
    }
}

fn flat(s: &Source, t: NodeId) -> bool {
    s.node(t).kind == "ArrayType"
        && s.role(t, "len").is_none()
        && s.node(t).op.is_empty()
        && s.role(t, "elem").is_some_and(|id| {
            matches!(
                s.text(id),
                "int"
                    | "uint"
                    | "i8"
                    | "i16"
                    | "i32"
                    | "i64"
                    | "u8"
                    | "u16"
                    | "u32"
                    | "u64"
                    | "f32"
                    | "f64"
                    | "bool"
            )
        })
}

fn signature(s: &Source, p: NodeId) -> Option<(NodeId, NodeId, NodeId)> {
    let decl = s.node(p).parent?;
    if !s.thor
        || s.node(decl).parent != Some(NodeId(0))
        || s.node(p).data["pure"] == true
        || crate::memory_verdict::claim::marked(s, decl)
    {
        return None;
    }
    let typ = s.role(p, "type")?;
    let [out] = s.node(s.role(typ, "results")?).children.as_ref() else {
        return None;
    };
    Some((single(s, decl, "names")?, s.role(typ, "params")?, *out))
}

fn recursive_view(r: &Resolver<'_>, at: Ref, p: NodeId) -> Option<(Ref, String)> {
    let s = &r.sources[at.file];
    let (name, params, out) = signature(s, p)?;
    let [param] = s.node(params).children.as_ref() else {
        return None;
    };
    let arg = single(s, *param, "names")?;
    let ty = s.role(*param, "type")?;
    if !flat(s, ty) || s.text(s.role(out, "type")?) != s.text(ty) || s.text(arg) == "_" {
        return None;
    }
    let body = s.role(p, "body")?;
    let [guard, tail] = s.node(body).children.as_ref() else {
        return None;
    };
    if s.node(*guard).kind != "If"
        || s.role(*guard, "else").is_some()
        || s.role(*guard, "init").is_some()
        || s.node(*tail).kind != "Return"
        || single(s, *tail, "values")? != at.node
    {
        return None;
    }
    let [base] = s.node(s.role(*guard, "body")?).children.as_ref() else {
        return None;
    };
    if s.node(*base).kind != "Return" {
        return None;
    }
    for expr in [single(s, *base, "values")?, single(s, at.node, "args")?] {
        let node = if s.node(expr).kind == "Slice" {
            s.role(expr, "expr")?
        } else {
            expr
        };
        if s.node(node).kind != "Ident" || r.symbols[r.symbol(Ref { node, ..at })?].name_node != arg
        {
            return None;
        }
    }
    let xs = s.text(arg);
    Some((Ref{node:name,..at},format!("If '{}' only reads '{xs}' and always returns a view of it, put @(contract={{.read({xs}), .return_view({xs})}}) above its declaration. Keep the owner alive through the last use of the result.",s.text(name))))
}

// A direct single-row append whose count is returned as a named success
// flag. Link the allocation to the actual parameter by identity, not text.
fn insertion(r: &Resolver<'_>, at: Ref) -> Option<(Ref, String)> {
    let caller = &r.sources[at.file];
    let decl = caller.node(at.node).parent?;
    if caller.node(decl).kind != "Declaration" || single(caller, decl, "values")? != at.node {
        return None;
    }
    let local = single(caller, decl, "names")?;
    let block = caller.node(decl).parent?;
    // Bounded lookahead for the direct guard following the allocation.
    let statements = &caller.node(block).children;
    let index =
        statements.partition_point(|x| caller.node(*x).span.start < caller.node(decl).span.start);
    if statements.get(index) != Some(&decl) {
        return None;
    }
    let branch = *statements.get(index + 1)?;
    if caller.node(branch).kind != "If" {
        return None;
    }
    let mut call = caller.role(branch, "cond")?;
    if caller.node(call).kind == "Unary" && caller.node(call).op == "!" {
        call = caller.role(call, "expr")?
    }
    let [_, row] = caller.group(call, "args") else {
        return None;
    };
    if caller.node(*row).kind != "Ident"
        || r.symbols[r.symbol(Ref { node: *row, ..at })?].name_node != local
    {
        return None;
    }
    let symbol = &r.symbols[r.symbol(Ref {
        node: caller.role(call, "callee")?,
        ..at
    })?];
    if !symbol.constant {
        return None;
    }
    let p = symbol.value?;
    let file = symbol.reference.file;
    let s = &r.sources[file];
    let (name, params, out) = signature(s, p)?;
    let [dest, src] = s.node(params).children.as_ref() else {
        return None;
    };
    let ptr = s.role(*dest, "type")?;
    let list = s.role(ptr, "elem")?;
    if s.node(ptr).kind != "PointerType"
        || s.node(list).kind != "DynamicArrayType"
        || !flat(s, s.role(*src, "type")?)
        || s.text(s.role(out, "type")?) != "bool"
    {
        return None;
    }
    let flag = s.text(single(s, out, "names")?);
    if flag == "_" {
        return None;
    }
    let [ret] = s.node(s.role(p, "body")?).children.as_ref() else {
        return None;
    };
    let cmp = single(s, *ret, "values")?;
    if s.node(*ret).kind != "Return" || s.node(cmp).kind != "Binary" {
        return None;
    }
    let append = s.role(cmp, "left")?;
    let op = s.role(append, "callee")?;
    if !r.native_builtin(Ref { file, node: op }, "append")
        || s.node(append).spans.contains_key("ellipsis")
    {
        return None;
    }
    let [dst, data] = s.group(append, "args") else {
        return None;
    };
    let formals = [single(s, *dest, "names")?, single(s, *src, "names")?];
    for (node, formal) in [*dst, *data].into_iter().zip(formals) {
        if s.node(node).kind != "Ident"
            || r.symbols[r.symbol(Ref { file, node })?].name_node != formal
        {
            return None;
        }
    }
    let cond = match (s.node(cmp).op.as_str(), s.text(s.role(cmp, "right")?)) {
        ("==" | ">=", "1") | ("!=" | ">", "0") => flag.to_owned(),
        ("!=" | "<", "1") | ("==" | "<=", "0") => format!("!{flag}"),
        _ => return None,
    };
    let (dst, data) = (s.text(*dst), s.text(*data));
    Some((Ref{file,node:name},format!("If '{}' transfers '{data}' only on insertion, put @(contract={{.take({data}) if {cond}, .owns({dst}, {data}) if {cond}}}) above its declaration. Release '{}' on failure and release inserted rows through the list.",s.text(name),caller.text(local))))
}

pub(super) fn explain(r: &Resolver<'_>, at: Ref, leak: bool) -> Option<(Ref, String)> {
    let s = &r.sources[at.file];
    if !s.thor || s.node(at.node).kind != "Call" {
        return None;
    }
    if leak {
        return insertion(r, at);
    }
    let id = r.symbol(Ref {
        node: s.role(at.node, "callee")?,
        ..at
    })?;
    let sym = &r.symbols[id];
    if sym.reference.file != at.file {
        return None;
    }
    if sym.parameter {
        let ty = sym.annotation?;
        if s.node(ty).kind != "ProcedureType" {
            return None;
        }
        let [field] = s.node(s.role(ty, "params")?).children.as_ref() else {
            return None;
        };
        let param = single(s, *field, "names")?;
        if !flat(s, s.role(*field, "type")?)
            || s.text(param) == "_"
            || s.role(ty, "results").is_some()
        {
            return None;
        }
        let x = s.text(param);
        return Some((Ref{node:sym.name_node,..at},format!("The callee's effects are unknown. If '{}' only reads its input, use a named callback type with @(contract={{.read({x})}}) above its declaration. Each target must satisfy the contract.", sym.name)));
    }
    let p = sym.value?;
    if s.node(p).kind != "Procedure"
        || s.ancestors(at.node)
            .find(|i| s.node(*i).kind == "Procedure")
            != Some(p)
    {
        return None;
    }
    recursive_view(r, at, p)
}
