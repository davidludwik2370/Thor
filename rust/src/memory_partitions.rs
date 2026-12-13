//! A launch loop is a partition only if each iteration uses the induction
//! variable itself. Compare binding identities, never just spellings. The
//! consumer still has to prove freshness, size, payload and synchronization.
use super::*;

pub(crate) struct Dispatch {
    pub index: Ref,
    pub bound: Ref,
    pub setup: Option<Ref>,
    pub handles: Ref,
    pub rows: Ref,
    pub launch: Ref,
    pub callback: Ref,
    pub fallback: Option<Ref>,
}

fn refers(r: &Resolver<'_>, at: Ref, binding: Ref) -> bool {
    r.sources[at.file].node(at.node).kind == "Ident"
        && r.symbol(at).is_some_and(|id| {
            let sym = &r.symbols[id];
            sym.reference.file == binding.file && sym.name_node == binding.node
        })
}
fn element(r: &Resolver<'_>, at: Ref, index: Ref) -> Option<Ref> {
    let s = &r.sources[at.file];
    let base = Ref {
        node: s.role(at.node, "expr")?,
        ..at
    };
    (s.node(at.node).kind == "Index"
        && s.node(base.node).kind == "Ident"
        && refers(
            r,
            Ref {
                node: s.role(at.node, "index")?,
                ..at
            },
            index,
        ))
    .then_some(base)
}
fn thread_call(r: &Resolver<'_>, call: Ref, name: &str) -> bool {
    let s = &r.sources[call.file];
    s.node(call.node).kind == "Call"
        && !s.node(call.node).spans.contains_key("ellipsis")
        && s.role(call.node, "callee").is_some_and(|node| {
            let c = Ref { node, ..call };
            r.library_member(c, "core:thread").as_deref() == Some(name)
                && crate::privileges::verified_library(r, c, "core:thread")
        })
}
pub(crate) fn dispatch(r: &Resolver<'_>, at: Ref) -> Option<Dispatch> {
    let s = &r.sources[at.file];
    let x = |node| Ref { node, ..at };
    let [i] = s.group(at.node, "names") else {
        return None;
    };
    let index = x(*i);
    let range = s.role(at.node, "expr")?;
    if s.node(at.node).kind != "Range"
        || !s.node(at.node).op.is_empty()
        || ["init", "label", "value_type", "index_type"]
            .iter()
            .any(|k| s.role(at.node, k).is_some())
        || s.node(*i).kind != "Ident"
        || s.node(range).kind != "Binary"
        || s.node(range).op != "..<"
        || s.text(s.role(range, "left")?) != "0"
    {
        return None;
    }
    let bound = x(s.role(range, "right")?);
    let body = s.role(at.node, "body")?;
    if s.node(body).kind != "Block" {
        return None;
    }
    let mut code = s.node(body).children.as_ref();
    let setup = if let [first, rest @ ..] = code {
        if s.node(*first).kind == "Declaration" {
            code = rest;
            Some(x(*first))
        } else {
            None
        }
    } else {
        return None;
    };
    let [assign, rest @ ..] = code else {
        return None;
    };
    if rest.len() > 1 || s.node(*assign).kind != "Assignment" || s.node(*assign).op != "=" {
        return None;
    }
    let [lhs] = s.group(*assign, "lhs") else {
        return None;
    };
    let [rhs] = s.group(*assign, "rhs") else {
        return None;
    };
    let launch = x(*rhs);
    let handles = element(r, x(*lhs), index)?;
    let args = s.group(*rhs, "args");
    let api = match args.len() {
        2 => "create_and_start_with_poly_data",
        3 => "create_and_start_with_poly_data2",
        4 => "create_and_start_with_poly_data3",
        5 => "create_and_start_with_poly_data4",
        _ => return None,
    };
    if !thread_call(r, launch, api)
        || args.iter().any(|v| s.node(*v).kind == "FieldValue")
        || s.node(args[0]).kind != "Unary"
        || s.node(args[0]).op != "&"
    {
        return None;
    }
    let rows = element(r, x(s.role(args[0], "expr")?), index)?;
    if r.symbol(handles)? == r.symbol(rows)? {
        return None;
    }
    Some(Dispatch {
        index,
        bound,
        setup,
        handles,
        rows,
        launch,
        callback: x(*args.last()?),
        fallback: rest.first().copied().map(x),
    })
}

fn only(s: &crate::ast::Source, body: NodeId) -> Option<NodeId> {
    if s.node(body).kind != "Block" {
        return None;
    }
    let [stmt] = s.node(body).children.as_ref() else {
        return None;
    };
    Some(*stmt)
}

fn guarded_call(r: &Resolver<'_>, at: Ref, op: &str) -> Option<(Ref, Ref)> {
    let s = &r.sources[at.file];
    let x = |node| Ref { node, ..at };
    let cond = s.role(at.node, "cond")?;
    if s.node(at.node).kind != "If"
        || s.role(at.node, "else").is_some()
        || s.role(at.node, "init").is_some()
        || s.node(cond).kind != "Binary"
        || s.node(cond).op != op
        || !r.native_builtin(x(s.role(cond, "right")?), "nil")
    {
        return None;
    }
    let stmt = only(s, s.role(at.node, "body")?)?;
    let call = s.role(stmt, "expr")?;
    if s.node(stmt).kind != "ExpressionStatement"
        || s.node(call).kind != "Call"
        || s.node(call).spans.contains_key("ellipsis")
    {
        return None;
    }
    Some((x(s.role(cond, "left")?), x(call)))
}

// Creation may fail independently at each index. The fallback, if present,
// must receive the same exclusive slot, callback and copied argument values.
pub(crate) fn failure_path(r: &Resolver<'_>, g: &Dispatch) -> bool {
    let Some(branch) = g.fallback else {
        return true;
    };
    let s = &r.sources[branch.file];
    let x = |node| Ref { node, ..branch };
    let same = |a, b| r.symbol(a).is_some_and(|i| r.symbol(b) == Some(i));
    (|| {
        let (test, call) = guarded_call(r, branch, "==")?;
        let args = s.group(call.node, "args");
        let initial = s.group(g.launch.node, "args");
        let cb = x(s.role(call.node, "callee")?);
        if !same(element(r, test, g.index)?, g.handles)
            || s.node(cb.node).kind != "Ident"
            || !same(cb, g.callback)
            || args.len() + 1 != initial.len()
            || s.node(args[0]).kind != "Unary"
            || s.node(args[0]).op != "&"
            || !same(element(r, x(s.role(args[0], "expr")?), g.index)?, g.rows)
        {
            return None;
        }
        args[1..]
            .iter()
            .zip(&initial[1..])
            .all(|(&a, &b)| {
                s.node(a).kind == "Ident" && s.node(b).kind == "Ident" && same(x(a), x(b))
                    || s.node(a).kind == "Literal"
                        && s.node(b).kind == "Literal"
                        && s.text(a) == s.text(b)
            })
            .then_some(())
    })()
    .is_some()
}

pub(crate) fn guarded_sweep(r: &Resolver<'_>, at: Ref, handles: Ref, name: &str) -> Option<Ref> {
    let s = &r.sources[at.file];
    let x = |node| Ref { node, ..at };
    let [item] = s.group(at.node, "names") else {
        return None;
    };
    if s.node(at.node).kind != "Range"
        || !s.node(at.node).op.is_empty()
        || s.node(*item).kind != "Ident"
        || ["init", "value_type", "index_type"]
            .iter()
            .any(|k| s.role(at.node, k).is_some())
    {
        return None;
    }
    let base = x(s.role(at.node, "expr")?);
    if s.node(base.node).kind != "Ident" || r.symbol(base)? != r.symbol(handles)? {
        return None;
    }
    let (test, call) = guarded_call(r, x(only(s, s.role(at.node, "body")?)?), "!=")?;
    let [arg] = s.group(call.node, "args") else {
        return None;
    };
    (refers(r, test, x(*item)) && refers(r, x(*arg), x(*item)) && thread_call(r, call, name))
        .then_some(base)
}
