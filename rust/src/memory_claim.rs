//! Optional checked specifications. No call is allowed to assume a user
//! declaration. Only the recursive edge of an induction may use a hypothesis.
use super::*;
use crate::{
    ast::Source,
    diagnostic::{Error, Result},
};

pub(crate) fn elements(s: &Source, attr: NodeId) -> Vec<NodeId> {
    s.group(attr, "elems")
        .iter()
        .copied()
        .filter(|i| s.text(s.role(*i, "field").unwrap_or(*i)) == "contract")
        .collect()
}

fn items(s: &Source, decl: NodeId) -> impl Iterator<Item = NodeId> + '_ {
    s.group(decl, "attributes")
        .iter()
        .flat_map(|a| elements(s, *a))
}
pub(crate) fn marked(s: &Source, decl: NodeId) -> bool {
    items(s, decl).next().is_some()
}

#[derive(PartialEq, Eq, Copy, Clone)]
enum Access {
    Read,
    Write,
    Exclusive,
    Consume,
    Take,
    Drain,
}
struct Contract {
    item: NodeId,
    paths: Vec<(usize, String)>,
    access: HashMap<usize, Access>,
    output: Option<Output>,
    result_fields: HashMap<String, Output>,
    // Both maps are keyed by the source parameter, independent of clause order.
    guards: HashMap<usize, bool>,
    owners: HashMap<usize, (usize, Option<bool>)>,
}
pub(super) fn takes_result(s: &Source, p: NodeId, i: usize) -> bool {
    s.node(p)
        .parent
        .and_then(|decl| parse(s, decl).ok())
        .is_some_and(|c| {
            (c.output == Some(Output::Owned)
                || matches!(&c.output, Some(Output::Tuple(slots)) if slots.contains(&Output::Owned))
                || c.result_fields.values().any(|v| *v == Output::Owned))
                && c.access.get(&i) == Some(&Access::Take)
                && !c.guards.contains_key(&i)
        })
}
// This query widens the separate lifetime analysis. It never provides
// positive evidence of a release, transfer, or safe verdict.
pub(crate) fn conditional_inputs(s: &Source, decl: NodeId) -> impl Iterator<Item = usize> {
    marked(s, decl)
        .then(|| parse(s, decl).ok())
        .flatten()
        .into_iter()
        .flat_map(|c| c.guards.into_keys())
}
// Offline proof replay consumes the resolved contract. Unknown effects
// never silently fall back to an unannotated call.
pub(crate) fn replay_call(s: &Source, decl: NodeId) -> Option<&'static str> {
    if !marked(s, decl) {
        return Some("call");
    }
    let c = parse(s, decl).ok()?;
    if c.access.len() != 1
        || !c.guards.is_empty()
        || !c.owners.is_empty()
        || !c.result_fields.is_empty()
    {
        return None;
    }
    match (c.access.get(&0)?, c.output) {
        (Access::Consume, None) => Some("consume"),
        (Access::Take, Some(Output::Owned)) => Some("transfer"),
        (Access::Read, Some(Output::Owned)) => Some("callOwner"),
        (Access::Read, Some(Output::From(indices, false))) if indices == [0] => Some("callView"),
        _ => None,
    }
}

fn parse(s: &Source, decl: NodeId) -> Result<Contract> {
    let mut list = items(s, decl);
    let item = list
        .next()
        .ok_or_else(|| Error::at(s, s.node(decl).span, "Expected @(contract)."))?;
    let error = |msg: &str| Error::at(s, s.node(item).span, format!("contract: {msg}"));
    if list.next().is_some() {
        return Err(error("Supply only one contract per procedure."));
    }
    let [p] = s.group(decl, "values") else {
        return Err(error("Expected a package-level proc."));
    };
    if s.node(decl).parent != Some(NodeId(0))
        || s.node(decl).kind != "Declaration"
        || s.node(decl).immutable
        || s.node(decl).mutable
        || s.group(decl, "names").len() != 1
        || !matches!(s.node(*p).kind.as_str(), "Procedure" | "ProcedureType")
        || s.node(*p).data["pure"] == true
        || s.node(*p).kind == "Procedure" && s.role(*p, "body").is_none()
    {
        return Err(error(
            "Expected an ordinary package-level proc with a body.",
        ));
    }
    let signature = if s.node(*p).kind == "ProcedureType" {
        *p
    } else {
        s.role(*p, "type")
            .ok_or_else(|| error("Missing procedure type."))?
    };
    let sig = s
        .role(signature, "params")
        .ok_or_else(|| error("Expected a parameter list."))?;
    let mut slots = HashMap::new();
    for (index, name) in s
        .node(sig)
        .children
        .iter()
        .flat_map(|f| s.group(*f, "names"))
        .enumerate()
    {
        if s.text(*name) != "_" {
            slots.insert(s.text(*name), index);
        }
    }
    let Some(set) = s.role(item, "value").filter(|v| {
        s.node(*v).kind == "Compound"
            && s.role(*v, "type").is_none()
            && !s.group(*v, "elems").is_empty()
    }) else {
        return Err(error(
            "Use a nonempty set such as @(contract={.read(xs), .return_view(xs)}).",
        ));
    };
    let arity = s
        .node(sig)
        .children
        .iter()
        .map(|f| s.group(*f, "names").len())
        .sum::<usize>();
    let mut results = vec![];
    if let Some(fs) = s.role(signature, "results") {
        for &f in s.node(fs).children.iter() {
            let names = s.group(f, "names");
            if names.is_empty() {
                results.push("")
            } else {
                results.extend(names.iter().map(|&n| s.text(n)))
            }
        }
    }
    let mut named_fields = HashMap::new();
    let mut paths = std::collections::BTreeSet::new();
    let mut fields = HashMap::new();
    for &clause in s.group(set, "elems") {
        let call = if s.node(clause).kind == "Binary" {
            s.role(clause, "left").unwrap_or(clause)
        } else {
            clause
        };
        for &a in s.group(call, "args") {
            if s.node(a).kind != "Selector" {
                continue;
            }
            let mut x = a;
            let mut parts = vec![];
            while s.node(x).kind == "Selector" {
                let k = s
                    .role(x, "field")
                    .ok_or_else(|| error("Expected a field name."))?;
                if s.node(k).kind != "Ident" {
                    return Err(error("Expected a field name."));
                }
                parts.push(s.text(k));
                x = s
                    .role(x, "expr")
                    .ok_or_else(|| error("Missing field source."))?;
            }
            if s.node(x).kind != "Ident" {
                return Err(error("Expected a parameter field."));
            }
            parts.reverse();
            if results.as_slice() == [s.text(x)]
                && s.text(x) != "_"
                && !slots.contains_key(s.text(x))
            {
                named_fields.insert(a, parts.join("."));
                continue;
            }
            let root = *slots
                .get(s.text(x))
                .ok_or_else(|| error("Unknown parameter in field path."))?;
            let key = (root, parts.join("."));
            paths.insert(key.clone());
            fields.insert(a, key);
        }
    }
    let paths: Vec<_> = paths.into_iter().collect();
    let lookup = |a: NodeId| -> Option<usize> {
        if s.node(a).kind == "Ident" {
            slots.get(s.text(a)).copied()
        } else {
            Some(arity + paths.binary_search(fields.get(&a)?).ok()?)
        }
    };
    let mut outputs = vec![Output::Plain; results.len()];
    let mut c = Contract {
        paths: Vec::new(),
        result_fields: HashMap::new(),
        item,
        access: HashMap::new(),
        output: None,
        guards: HashMap::new(),
        owners: HashMap::new(),
    };
    let mut ownership_sites = Vec::new();
    for &entry in s.group(set, "elems") {
        let clause = entry;
        let err = |msg: &str| Error::at(s, s.node(entry).span, format!("contract: {msg}"));
        let (entry, guard) = if s.node(entry).kind == "Binary" && s.node(entry).op == "if" {
            let cond = s
                .role(entry, "right")
                .ok_or_else(|| err("Missing result guard."))?;
            let positive = !(s.node(cond).kind == "Unary" && s.node(cond).op == "!");
            let key = if positive {
                cond
            } else {
                s.role(cond, "expr")
                    .ok_or_else(|| err("Missing result name."))?
            };
            let valid = s
                .role(*p, "type")
                .and_then(|t| s.role(t, "results"))
                .is_some_and(|results| {
                    let [f] = s.node(results).children.as_ref() else {
                        return false;
                    };
                    let [name] = s.group(*f, "names") else {
                        return false;
                    };
                    s.node(key).kind == "Ident"
                        && s.text(key) != "_"
                        && s.text(*name) == s.text(key)
                        && s.role(*f, "type").is_some_and(|t| s.text(t) == "bool")
                });
            if !valid {
                return Err(err("Use 'if ok' or 'if !ok' with the procedure's single named bool result, e.g. -> (ok: bool)."));
            }
            (
                s.role(entry, "left")
                    .ok_or_else(|| err("Missing guarded clause."))?,
                Some(positive),
            )
        } else {
            (entry, None)
        };
        let is_call = s.node(entry).kind == "Call";
        let op = s.role(entry, "callee").unwrap_or(entry);
        let Some(field) = s
            .node(op)
            .children
            .first()
            .filter(|f| s.node(op).kind == "ImplicitSelector" && s.node(**f).kind == "Ident")
        else {
            return Err(err(
                "Each clause must begin with a dot, e.g. .read(xs) or .return_owned.",
            ));
        };
        let operation = s.text(*field);
        if guard.is_some() && !matches!(operation, "take" | "consume" | "owns") {
            return Err(err("Only .take, .consume and .owns accept a result guard."));
        }
        if operation == "owns" {
            let [parent, source] = s.group(entry, "args") else {
                return Err(err(
                    "Use .owns(destination, data) with two parameter names.",
                ));
            };
            if !is_call
                || s.node(entry).spans.contains_key("ellipsis")
                || [parent, source]
                    .iter()
                    .any(|id| s.node(**id).kind != "Ident")
            {
                return Err(err("Use two parameter names in .owns(destination, data)."));
            }
            let slot = |id| {
                slots
                    .get(s.text(id))
                    .copied()
                    .ok_or_else(|| err(&format!("Unknown parameter '{}'.", s.text(id))))
            };
            let (dst, src) = (slot(*parent)?, slot(*source)?);
            if dst == src {
                return Err(err("The destination cannot own itself."));
            }
            ownership_sites.push((clause, *source, src, dst, guard));
            if c.owners.insert(src, (dst, guard)).is_some() {
                return Err(err("Only one destination may own a given input."));
            }
            continue;
        }
        let mut result_args = s.group(entry, "args");
        let mut result_slot = None;
        if results.len() > 1 && matches!(operation, "return_view" | "return_owned") {
            let Some((&key, rest)) = result_args.split_first() else {
                return Err(err(
                    "Name the result first, e.g. .return_owned(data) or .return_view(part, xs).",
                ));
            };
            let index = results
                .iter()
                .position(|&name| name == s.text(key) && name != "_" && s.node(key).kind == "Ident")
                .ok_or_else(|| err("Unknown result name."))?;
            if outputs[index] != Output::Plain {
                return Err(err("Duplicate ownership clause for this result."));
            }
            result_slot = Some(index);
            result_args = rest;
        }
        let result_field = result_args.first().and_then(|key| named_fields.get(key));
        if result_field.is_some() && matches!(operation, "return_owned" | "return_view") {
            result_args = &result_args[1..];
        }
        let output = if operation == "return_view" {
            let args = result_args;
            if !is_call || args.is_empty() || s.node(entry).spans.contains_key("ellipsis") {
                return Err(err(
                    ".return_view requires one or more slice parameter names.",
                ));
            }
            let mut origins = vec![];
            for &arg in args {
                if !matches!(s.node(arg).kind.as_str(), "Ident" | "Selector") {
                    return Err(err("Use a parameter name in .return_view."));
                }
                let name = s.text(arg);
                origins
                    .push(lookup(arg).ok_or_else(|| err(&format!("Unknown parameter '{name}'.")))?);
            }
            origins.sort_unstable();
            if origins.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(err("Duplicate source in .return_view."));
            }
            Output::From(origins, false)
        } else if operation == "return_owned" {
            if is_call
                && (result_slot.is_none() && result_field.is_none()
                    || !result_args.is_empty()
                    || s.node(entry).spans.contains_key("ellipsis"))
            {
                return Err(err("Write .return_owned without parentheses."));
            }
            Output::Owned
        } else {
            let access = match operation {
                "read"=>Access::Read,
                "write"=>Access::Write,
                "exclusive"=>Access::Exclusive,
                "consume"=>Access::Consume,
                "take"=>Access::Take,
                "drain"=>Access::Drain,
                _=>return Err(err(&format!("Unknown operation '.{operation}'. Expected .read, .write, .exclusive, .consume, .take, .owns, .drain, .return_view or .return_owned."))),
            };
            let [arg] = s.group(entry, "args") else {
                return Err(err(&format!(".{operation} requires one parameter name.")));
            };
            if !is_call
                || !matches!(s.node(*arg).kind.as_str(), "Ident" | "Selector")
                || s.node(entry).spans.contains_key("ellipsis")
            {
                return Err(err(&format!(
                    ".{operation} expects a parameter name, e.g. .{operation}(xs)."
                )));
            }
            let name = s.text(*arg);
            let Some(slot) = lookup(*arg) else {
                return Err(err(&format!("Unknown parameter '{name}'.")));
            };
            if let Some(g) = guard {
                c.guards.insert(slot, g);
            }
            if c.access.insert(slot, access).is_some() {
                return Err(err(&format!("Duplicate permission for '{name}'.")));
            }
            continue;
        };
        if let Some(field) = result_field {
            if c.result_fields.insert(field.clone(), output).is_some() {
                return Err(err("Duplicate ownership clause for this result field."));
            }
            continue;
        }
        if let Some(index) = result_slot {
            outputs[index] = output;
            continue;
        }
        if c.output.replace(output).is_some() {
            return Err(err("Specify only one result."));
        }
    }
    if outputs.len() > 1 {
        c.output = Some(Output::Tuple(outputs))
    }
    let entries = match &c.output {
        Some(Output::Tuple(parts)) => parts.as_slice(),
        _ => c.output.as_slice(),
    };
    for output in entries.iter().chain(c.result_fields.values()) {
        if let Output::From(origins, _) = output {
            if origins.iter().any(|i| {
                !matches!(
                    c.access.get(i),
                    Some(Access::Read | Access::Write | Access::Exclusive)
                )
            }) {
                return Err(error(
                    "A returned view requires .read, .write or .exclusive on every live source.",
                ));
            }
        }
    }
    // Diagnose the first mismatch in source order, including its guard.
    for (site, source, src, dst, guard) in ownership_sites {
        let error = |msg: &str| Error::at(s, s.node(site).span, format!("contract: {msg}"));
        if c.access.get(&src) != Some(&Access::Take) || c.guards.get(&src).copied() != guard {
            let when = match guard {
                None => String::new(),
                Some(yes) => format!(" if {}{}", if yes { "" } else { "!" }, results[0]),
            };
            return Err(error(&format!("Pair .owns(destination, data) with .take(data) using the same result guard. For this input use .take({}){when}.", s.text(source))));
        }
        if !matches!(c.access.get(&dst), None | Some(Access::Write)) {
            return Err(error(
                "An .owns destination must be writable. Omit its permission or use .write.",
            ));
        }
    }
    c.paths = paths;
    Ok(c)
}

pub(super) fn exclusive(s: &Source, decl: NodeId) -> Option<Vec<usize>> {
    if !marked(s, decl) {
        return Some(vec![]);
    }
    Some(
        parse(s, decl)
            .ok()?
            .access
            .into_iter()
            .filter_map(|(i, access)| (access == Access::Exclusive).then_some(i))
            .collect(),
    )
}

// Retain the original declaration as context without making an entire
// attribute the error range. The same locations feed the terminal and TLS.
fn related(error: &mut Error, s: &Source, node: NodeId, message: &str) {
    let span = s.node(node).span;
    let (line, column) = s.position(span.start);
    let (end_line, end_column) = s.position(span.end);
    error.diagnostics[0]["related"] = json!([{"message":message, "pos":{
        "file":s.path, "offset":span.start, "end_offset":span.end,
        "line":line, "column":column, "end_line":end_line, "end_column":end_column
    }}]);
}

impl Contract {
    // Resolve printed names only on failure. Record projections follow the
    // original parameters in the same order as the summary's field list.
    fn name(s: &Source, summary: &Summary, i: usize) -> String {
        let arity = summary.params.len() - summary.paths.len();
        if i < arity {
            s.text(summary.params[i].0.node).to_owned()
        } else {
            let (root, field) = &summary.paths[i - arity];
            format!("{}.{field}", s.text(summary.params[*root].0.node))
        }
    }

    fn clause(&self, s: &Source, name: Option<&str>) -> Option<NodeId> {
        let set = s.role(self.item, "value")?;
        s.group(set, "elems").iter().copied().find(|&node| {
            let call = s.role(node, "left").unwrap_or(node);
            let op = s.role(call, "callee").unwrap_or(call);
            match name {
                None => matches!(s.text(op), ".return_view" | ".return_owned"),
                Some(path) => !matches!(s.text(op), ".return_view" | ".return_owned" | ".owns")
                    && s.group(call, "args").first().is_some_and(|&arg| s.text(arg) == path),
            }
        })
    }

    // Only look for supporting evidence after an effect mismatch. If the
    // actual writer is indirect, fall back to the parameter declaration.
    fn direct_write(r: &Resolver<'_>, p: Ref, name: Ref) -> Option<NodeId> {
        let s = &r.sources[p.file];
        let body = s.role(p.node, "body")?;
        s.descendants(body).take(values::WORK_LIMIT).find(|&n| {
            if s.node(n).kind != "Assignment" { return false; }
            s.group(n, "lhs").iter().any(|&lhs| {
                s.node(lhs).kind == "Index" && s.role(lhs, "expr").is_some_and(|x| {
                    s.node(x).kind == "Ident" && r.symbol(Ref {node:x,..p}).is_some_and(|id| {
                        let sym = &r.symbols[id];
                        sym.name_node == name.node && sym.reference.file == name.file
                    })
                })
            })
        })
    }

    fn check(&self, r: &Resolver<'_>, p: Ref, summary: &Summary) -> Result<()> {
        let s = &r.sources[p.file];
        let fail = |msg: String| Error::at(s, s.node(self.item).span, format!("contract: {msg}"));
        if self.paths != summary.paths {
            let hint = "Name every slice field of the record exactly once, e.g. .read(data.items).";
            if let Some((root, field)) = summary.paths.iter().find(|path| self.paths.binary_search(path).is_err()) {
                return Err(fail(format!("{hint} Missing permission for '{}.{field}'.", s.text(summary.params[*root].0.node))));
            }
            return Err(fail(format!("{hint} Check for unknown fields.")));
        }
        for (i, (name, kind, e)) in summary.params.iter().enumerate() {
            if matches!(kind, Kind::Destination(_)) {
                if !self.owners.values().any(|(parent, _)| *parent == i) {
                    return Err(fail(format!(
                        "Specify which input '{}' receives with .owns.",
                        s.text(name.node)
                    )));
                }
                continue;
            }
            if self.owners.values().any(|(parent, _)| *parent == i) {
                return Err(fail(format!(
                    "The destination '{}' must be a writable slot or list pointer.",
                    s.text(name.node)
                )));
            }
            if e.when != self.guards.get(&i).copied() || e.owner != self.owners.get(&i).map(|p| p.0)
            {
                return Err(fail(format!("The transfer of '{}' does not match its destination or result guard. Check every return, including failure.",s.text(name.node))));
            }
            let ok = match self.access.get(&i) {
                None => matches!(kind, Kind::Plain | Kind::Record(_) | Kind::Callback(_)),
                Some(Access::Read) => {
                    matches!(kind, Kind::Buffer | Kind::Rows)
                        && !e.write
                        && !e.consume
                        && !e.drain
                        && !e.exclusive
                }
                Some(Access::Write) => {
                    matches!(kind, Kind::Buffer | Kind::Rows)
                        && !e.consume
                        && !e.drain
                        && !e.exclusive
                }
                Some(Access::Exclusive) => *kind == Kind::Buffer && !e.consume && !e.drain,
                Some(Access::Consume) => e.consume && !e.forwarded,
                Some(Access::Take) => e.consume && *kind == Kind::Buffer,
                Some(Access::Drain) => e.drain && !e.consume,
            };
            if !ok {
                let path = Self::name(s, summary, i);
                let (actual, hint) = if e.forwarded {
                    ("forwarded", format!("Use .take({path}) for a transfer, or release it inside the procedure."))
                } else if e.consume {
                    ("released", format!("Use .consume({path}) if this procedure should release it. The caller must then give up the whole owner."))
                } else if e.drain {
                    ("drained", format!("Use .drain({path}) if the caller should keep the outer slice."))
                } else if e.exclusive {
                    ("used exclusively", format!("Use .exclusive({path}) and pass a distinct owner."))
                } else if e.write {
                    ("written", format!("Use .write({path}) if mutation is intended, or remove the write."))
                } else if *kind == Kind::Plain {
                    ("a scalar", "Omit scalar parameters from the contract.".to_owned())
                } else if matches!(kind, Kind::Record(_)) {
                    ("a record", "Give a permission for each slice field, using its full path.".to_owned())
                } else if !matches!(kind, Kind::Buffer | Kind::Rows) {
                    ("not a slice", "Use permissions only on slice parameters and their fields.".to_owned())
                } else {
                    ("borrowed", format!("Use .read({path}) for a read-only borrow, or implement the promised transfer on every normal return."))
                };
                let location = self.clause(s, Some(&path)).unwrap_or(name.node);
                let mut err = Error::at(s, s.node(location).span, format!("contract: Parameter '{path}' is {actual}. {hint}"));
                if let Some(write) = (*kind == Kind::Buffer && e.write && !e.consume)
                    .then(|| Self::direct_write(r, p, *name)).flatten() {
                    related(&mut err, s, write, "This assignment writes through the parameter.");
                } else if location != name.node {
                    related(&mut err, s, name.node, "This parameter supplies the storage.");
                }
                return Err(err);
            }
        }
        if matches!(summary.output, Output::Record(..)) || !self.result_fields.is_empty() {
            let mut leaves = HashMap::new();
            fn collect<'a>(o: &'a Output, path: String, leaves: &mut HashMap<String, &'a Output>) {
                match o {
                    Output::Record(_, items) => {
                        for (k, v) in items {
                            let name = if path.is_empty() {
                                k.clone()
                            } else {
                                format!("{path}.{k}")
                            };
                            collect(v, name, leaves);
                        }
                    }
                    Output::Plain => (),
                    _ => {
                        leaves.insert(path, o);
                    }
                }
            }
            collect(&summary.output, String::new(), &mut leaves);
            if self.output.is_some()
                || !matches!(summary.output, Output::Record(..))
                || leaves.len() != self.result_fields.len()
                || leaves
                    .iter()
                    .any(|(k, v)| self.result_fields.get(k) != Some(*v))
            {
                return Err(fail("Describe each returned slice field with its exact ownership, e.g. .return_owned(result.data) or .return_view(result.part, xs).".into()));
            }
            return Ok(());
        }
        let ok = match (&self.output, &summary.output) {
            (None, Output::Unit | Output::Plain) | (Some(Output::Owned), Output::Owned) => true,
            (Some(Output::From(i, _)), Output::From(j, _)) => i == j,
            (Some(Output::Tuple(a)), Output::Tuple(b)) => a == b,
            _ => false,
        };
        if !ok {
            let hint = match &summary.output {
                Output::From(indices, _) => {
                    let names = indices.iter().map(|&i| Self::name(s, summary, i)).collect::<Vec<_>>().join(", ");
                    let reason = if indices.len() > 2 {
                        "Cover every possible source of the view."
                    } else if indices.len() == 2 {
                        "Both returns must be covered by .return_view."
                    } else { "The result borrows its input." };
                    format!("{reason} Use .return_view({names}) and keep every source alive through the last use.")
                }
                Output::Owned => "Use .return_owned. The caller receives a whole owner and must release or transfer it.".into(),
                Output::Tuple(_) => "Name each slice result first in .return_owned(result) or .return_view(result, source). Omit scalar results.".into(),
                _ => "Remove the result clause for a scalar or empty result.".into(),
            };
            let location = if matches!(&summary.output, Output::Tuple(_)) { self.item }
                else { self.clause(s, None).unwrap_or(self.item) };
            return Err(Error::at(s, s.node(location).span, format!("contract: Result ownership differs from the body. {hint}")));
        }
        Ok(())
    }
}

#[path = "memory_contract_build.rs"]
mod build;
pub(crate) use build::{present, validate};

impl Proof<'_, '_, '_> {
    // Partial correctness by induction on the number of returning calls.
    // Only assume the result relation at a direct tail call with live inputs.
    // Its origin must map back to the same formal as the nonrecursive exit.
    pub(super) fn inductive_view(
        &mut self,
        p: Ref,
        body: Ref,
        params: &[(Ref, Kind, Effect)],
        st: &mut State,
        d: usize,
    ) -> Option<Value> {
        let s = &self.r.sources[p.file];
        let at = |node| Ref { node, ..p };
        let contract = parse(s, s.node(p.node).parent?).ok()?;
        let Some(Output::From(origins, _)) = contract.output else {
            return None;
        };
        let &[origin] = origins.as_slice() else {
            return None;
        };
        if contract.access.values().any(|a| *a != Access::Read) {
            return None;
        }
        let mut statements = s
            .node(body.node)
            .children
            .iter()
            .copied()
            .filter(|i| !comment_group(s, *i));
        let guard = statements.next()?;
        let tail = statements.next()?;
        if statements.next().is_some()
            || s.node(guard).kind != "If"
            || ["init", "else", "label"]
                .iter()
                .any(|k| s.role(guard, k).is_some())
        {
            return None;
        }
        let arm = s.role(guard, "body")?;
        let [base] = s.node(arm).children.as_ref() else {
            return None;
        };
        if s.node(arm).kind != "Block"
            || s.node(*base).kind != "Return"
            || s.node(tail).kind != "Return"
        {
            return None;
        }
        let ([leaf], [call]) = (s.group(*base, "values"), s.group(tail, "values")) else {
            return None;
        };
        let n = st.objects.len();
        self.plain(at(s.role(guard, "cond")?), st, d + 1)?;
        let base_view = self.view(at(*leaf), st, d + 1)?;
        st.read(base_view)?;
        if s.node(*call).spans.contains_key("ellipsis") {
            return None;
        }
        let callee = at(s.role(*call, "callee")?);
        if s.node(callee.node).kind != "Ident"
            || self.procedures.get(&self.shapes.procedure(callee, d + 1)?) != Some(&p)
        {
            return None;
        }
        let args = s.group(*call, "args");
        if args.len() != params.len() {
            return None;
        }
        let mut step_origin = None;
        for (i, (&arg, (_, kind, _))) in args.iter().zip(params).enumerate() {
            match kind {
                Kind::Plain => self.plain(at(arg), st, d + 1)?,
                Kind::Buffer => {
                    let view = self.view(at(arg), st, d + 1)?;
                    st.read(view)?;
                    if i == origin {
                        step_origin = st
                            .roots(&view)
                            .iter()
                            .all(|&id| st.objects[id].param == Some(origin))
                            .then_some(origin);
                    }
                }
                _ => return None,
            }
        }
        if !st
            .roots(&base_view)
            .iter()
            .all(|&id| st.objects[id].param == Some(origin))
        {
            self.conflicts.insert(
                p,
                (
                    *leaf,
                    "The base case must return a view of the parameter named by return_view.",
                ),
            );
            return None;
        }
        if step_origin != Some(origin) {
            self.conflicts.insert(p,(args[origin],"The recursive call must pass a view of the original return_view parameter in this position."));
            return None;
        }
        if st.objects.len() != n
            || st
                .objects
                .iter()
                .any(|o| o.effect.write || o.effect.consume || o.effect.drain)
        {
            return None;
        }
        for site in [guard, *base, tail, *call] {
            self.step(at(site), d)?;
            self.coverage.checked(at(site));
        }
        Some(Value::Buffer(View {
            whole: false,
            ..base_view
        }))
    }
}

impl Proof<'_, '_, '_> {
    fn access_bound(c: &Contract, kind: Kind, index: usize) -> Option<Effect> {
        let mut e = Effect::default();
        match (kind, c.access.get(&index)) {
            (Kind::Plain | Kind::Record(_), None) => (),
            (Kind::Buffer, Some(access)) => {
                e.read = true;
                match access {
                    Access::Read => (),
                    Access::Write => e.write = true,
                    Access::Exclusive => {
                        e.write = true;
                        e.exclusive = true
                    }
                    Access::Consume => {
                        e.write = true;
                        e.consume = true
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
        Some(e)
    }

    // Induct on the height of a finite returning call tree. A recursive
    // call must satisfy exactly the same entry conditions as an outside
    // caller. Returning paths still have to discharge the whole contract.
    pub(super) fn recursion_bound(
        &self,
        p: Ref,
        decl: NodeId,
        params: &[(Ref, Kind, Effect)],
        paths: &[(usize, String)],
        out: Option<Kind>,
    ) -> Option<Summary> {
        let c = parse(&self.r.sources[p.file], decl).ok()?;
        if !c.owners.is_empty()
            || !c.guards.is_empty()
            || c.paths != paths
            || c.output.is_some()
            || !c.result_fields.is_empty()
        {
            return None;
        }
        let mut params = params.to_vec();
        for (i, (_, kind, e)) in params.iter_mut().enumerate() {
            *e = Self::access_bound(&c, *kind, i)?;
        }
        Some(Summary {
            params,
            paths: paths.to_vec(),
            output: if out.is_none() {
                Output::Unit
            } else {
                Output::Plain
            },
            selection: None,
        })
    }

    // A callback signature is a requirement, never a proof of an arbitrary
    // implementation. Application checks a known target against this shape.
    fn callback_record(&mut self, ty: Ref, prefix: &str, c: &Contract, d: usize) -> Option<Output> {
        let mut fields = vec![];
        for (k, t, specialized) in self.field_types(ty, d)? {
            let path = if prefix.is_empty() {
                k.clone()
            } else {
                format!("{prefix}.{k}")
            };
            let out = match specialized.or_else(|| self.kind(t))? {
                Kind::Plain => Output::Plain,
                Kind::Record(child) => self.callback_record(child, &path, c, d + 1)?,
                Kind::Buffer => c.result_fields.get(&path)?.clone(),
                _ => return None,
            };
            fields.push((k, out))
        }
        fields.sort_by(|a, b| a.0.cmp(&b.0));
        Some(Output::Record(ty, fields))
    }

    pub(super) fn callback_signature(&mut self, p: Ref, d: usize) -> Option<Summary> {
        let s = &self.r.sources[p.file];
        let c = parse(s, s.node(p.node).parent?).ok()?;
        if !c.owners.is_empty() || !c.guards.is_empty() {
            return None;
        }
        let mut params = vec![];
        for &f in s.node(s.role(p.node, "params")?).children.iter() {
            if s.role(f, "default").is_some()
                || s.node(f).data["variadic"] == true
                || s.group(f, "names").is_empty()
            {
                return None;
            }
            let kind = self.kind(Ref {
                node: s.role(f, "type")?,
                ..p
            })?;
            for &node in s.group(f, "names") {
                let e = Self::access_bound(&c, kind, params.len())?;
                params.push((Ref { node, ..p }, kind, e));
            }
        }
        let mut paths = vec![];
        let mut state = State::default();
        let arity = params.len();
        for i in 0..arity {
            if let Kind::Record(ty) = params[i].1 {
                self.formal_record(ty, &mut state, i, "", &mut params, &mut paths, d + 1)?;
            }
        }
        if c.paths != paths {
            return None;
        }
        for i in arity..params.len() {
            params[i].2 = Self::access_bound(&c, params[i].1, i)?;
        }
        let compatible = |kind: &Kind, output: &Output| {
            matches!(
                (kind, output),
                (Kind::Plain, Output::Plain) | (Kind::Buffer, Output::Owned | Output::From(..))
            )
        };
        let output = if let Some(node) = s.role(p.node, "results") {
            let fields = Ref { node, ..p };
            let single = match s.node(node).children.as_slice() {
                [f] if s.group(*f, "names").len() == 1 => self.kind(Ref {
                    node: s.role(*f, "type")?,
                    ..p
                }),
                _ => None,
            };
            if let Some(Kind::Record(ty)) = single {
                self.callback_record(ty, "", &c, d + 1)?
            } else {
                let kinds = self.result_kinds(fields)?;
                match (kinds.as_slice(), &c.output) {
                    ([Kind::Plain], None) => Output::Plain,
                    ([k], Some(v)) if compatible(k, v) => v.clone(),
                    (ks, Some(v @ Output::Tuple(parts)))
                        if ks.len() == parts.len()
                            && ks.iter().zip(parts).all(|(k, p)| compatible(k, p)) =>
                    {
                        v.clone()
                    }
                    _ => return None,
                }
            }
        } else if c.output.is_none() {
            Output::Unit
        } else {
            return None;
        };
        Some(Summary {
            params,
            output,
            selection: None,
            paths,
        })
    }
}
