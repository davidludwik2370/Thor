//! The reviewed formatter registry has exactly one publishing site. Its
//! address is never handed to application code, and destruction detaches
//! it from fmt before the local storage (or its heap box) goes away.
use super::*;

pub(crate) struct Registry {
    statements: Vec<Ref>,
    calls: [Ref; 3],
}
impl Registry {
    pub(super) fn statement(&self, at: Ref) -> bool {
        self.statements.contains(&at)
    }
    pub(crate) fn operation(&self, at: Ref) -> bool {
        self.calls.contains(&at)
    }
}

// A declaration with a new pointer also needs an earlier defer free. The
// short setup sequence must not contain a return, branch or additional
// effect between publication and scheduling destruction.
pub(crate) fn reviewed(r: &Resolver<'_>) -> Option<Registry> {
    let mut set = None;
    for (file, s) in r
        .sources
        .iter()
        .enumerate()
        .filter(|(_, s)| !s.shared_native && !s.excluded)
    {
        if !s.raw.contains("formatter") {
            continue;
        }
        for (i, n) in s.nodes.iter().enumerate() {
            if n.kind != "Ident" {
                continue;
            }
            let id = NodeId(i);
            match s.text(id) {
                "set_user_formatters" if set.is_none() => {
                    let call = s.ancestors(id).find(|&p| s.node(p).kind == "Call")?;
                    set = Some(Ref { file, node: call });
                }
                "set_user_formatters" | "register_user_formatter" | "_user_formatters" => {
                    return None
                }
                _ => {}
            }
        }
    }
    let site = set?;
    let s = &r.sources[site.file];
    let at = |node| Ref { node, ..site };
    let [arg] = s.group(site.node, "args") else {
        return None;
    };
    let heap = s.node(*arg).kind == "Ident";
    let target = |v| {
        if heap {
            Some(v)
        } else if s.node(v).kind == "Unary" && s.node(v).op == "&" {
            s.role(v, "expr")
        } else {
            None
        }
    };
    let root = target(*arg)?;
    let decl = r.symbols[r.symbol(at(root))?].reference;
    if decl.file != site.file
        || s.node(decl.node).kind != "Declaration"
        || !s.node(decl.node).mutable
        || !plain_local_attributes(s, decl.node)
        || !crate::scoped::names(s, decl.node).is_empty()
    {
        return None;
    }
    let [name] = s.group(decl.node, "names") else {
        return None;
    };
    let block = s.node(decl.node).parent?;
    if s.node(block).kind != "Block" {
        return None;
    }
    let ty = if heap {
        let [v] = s.group(decl.node, "values") else {
            return None;
        };
        let [ty] = s.group(*v, "args") else {
            return None;
        };
        if s.role(decl.node, "type").is_some()
            || s.node(*v).kind != "Call"
            || !r.native_builtin(at(s.role(*v, "callee")?), "new")
        {
            return None;
        }
        *ty
    } else {
        if !s.group(decl.node, "values").is_empty() {
            return None;
        }
        s.role(decl.node, "type")?
    };
    if s.node(ty).kind != "MapType"
        || s.node(s.role(ty, "key")?).kind != "TypeidType"
        || r.library_member(at(s.role(ty, "value")?), "core:fmt")
            .as_deref()
            != Some("User_Formatter")
    {
        return None;
    }
    let mut rest = s
        .node(block)
        .children
        .iter()
        .copied()
        .skip_while(|&id| id != decl.node)
        .skip(1)
        .filter(|&id| !comment_group(s, id));
    let mut statements = vec![decl];
    let mut uses = vec![*name];
    let mut take = |deferred: bool, library: &str, member: &str| {
        let id = rest.next()?;
        let expr = if deferred {
            if s.node(id).kind != "Defer" {
                return None;
            }
            s.role(id, "stmt")?
        } else {
            id
        };
        if s.node(expr).kind != "ExpressionStatement" {
            return None;
        }
        let call = s.role(expr, "expr")?;
        if s.node(call).kind != "Call" || s.node(call).spans.contains_key("ellipsis") {
            return None;
        }
        let callee = at(s.role(call, "callee")?);
        let [arg] = s.group(call, "args") else {
            return None;
        };
        let var = target(*arg)?;
        if s.node(var).kind != "Ident" || r.symbols[r.symbol(at(var))?].reference != decl {
            return None;
        }
        if library.is_empty() {
            if !r.native_builtin(callee, member) {
                return None;
            }
        } else if !crate::privileges::verified_library(r, callee, library)
            || crate::evaluation::library_member(r, callee, library).as_deref() != Some(member)
        {
            return None;
        }
        statements.push(at(id));
        uses.push(var);
        Some(at(call))
    };
    if heap {
        take(true, "", "free")?;
    }
    let add = take(false, "thor:format", "add_big_formatters")?;
    let publish = take(false, "core:fmt", "set_user_formatters")?;
    let destroy = take(true, "thor:format", "destroy_formatter_registry")?;
    if publish != site {
        return None;
    }
    // Check *all* mentions, including deferred statements and aliases.
    // Reject ambiguous shadowing too. There is only one candidate per project.
    if s.descendants(block)
        .any(|v| s.node(v).kind == "Ident" && s.text(v) == s.text(*name) && !uses.contains(&v))
    {
        return None;
    }
    Some(Registry {
        statements,
        calls: [add, publish, destroy],
    })
}
