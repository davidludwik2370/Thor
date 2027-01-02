//! Keep native defer exit selection and translate its location after emission.
use super::sourceidentity::{active_procedure, location_procedure};
use super::*;
use std::ops::Bound::{Excluded, Unbounded};

struct LocationRow {
    line: i32,
    column: i32,
    end_column: usize,
    source_line: i32,
    source_column: i32,
    exact: bool,
    forwarded: bool,
}

impl Lower<'_, '_> {
    fn deferred_owner(&self, id: NodeId) -> Option<NodeId> {
        let owner = active_procedure(self.source, id)?;
        self.source
            .ancestors(id)
            .take_while(|parent| *parent != owner)
            .any(|parent| self.source.node(parent).kind == "Defer")
            .then_some(owner)
    }

    fn branch_value(&self, owner: NodeId) -> String {
        self.branch_captures
            .iter()
            .rev()
            .find(|(procedure, _)| *procedure == owner)
            .map(|(_, parameter)| parameter.clone())
            .unwrap_or_else(|| "#branch_location".into())
    }

    pub(super) fn branch_location(&mut self, id: NodeId) -> Option<Code> {
        // Leave invalid uses to Odin, including its lazy native when checking.
        let owner = self.deferred_owner(id)?;
        let value = self.branch_value(owner);
        if self.source_mode() == "none" {
            return Some(self.g(value, id));
        }
        self.branch_procedures.insert(owner);
        let runtime = format!("{}source_runtime", self.prefix);
        self.modules.insert(runtime, "base:runtime".into());
        // Prime hygiene before the import footer is emitted.
        for name in ["int", "i32", "bool", "string", "len"] {
            self.native(name);
        }
        let body = self.source.role(owner, "body")?;
        let forwarded = if self.exit_locations(owner) {
            format!(", {}exit_location", self.prefix)
        } else { String::new() };
        let procedure = self.source_string(&location_procedure(self.source, body), "P");
        Some(self.g(
            format!(
                "{}map_branch_location({value}, {}{forwarded})",
                self.prefix,
                json!(procedure)
            ),
            id,
        ))
    }

    pub(super) fn capture_branch_location(
        &mut self,
        id: NodeId,
        params: &mut Vec<String>,
        args: &mut Vec<Code>,
    ) -> Option<(NodeId, String)> {
        // Only a directive borrowed from the surrounding defer needs capture.
        // A defer declared inside the helper retains its own native exit site.
        let owner = self.deferred_owner(id)?;
        let needed = std::iter::once(id)
            .chain(self.source.descendants(id))
            .any(|child| {
                let node = self.source.node(child);
                node.kind == "Directive"
                    && self.source.names.get(node.name) == "branch_location"
                    && active_procedure(self.source, child) == Some(owner)
            });
        if !needed {
            return None;
        }
        let runtime = format!("{}source_runtime", self.prefix);
        self.modules.insert(runtime.clone(), "base:runtime".into());
        let parameter = format!("{}branch_capture", self.prefix);
        params.push(format!("{parameter}: {runtime}.Source_Code_Location"));
        args.push(self.g(self.branch_value(owner), id).region(
            &self.source.path,
            self.source.node(id).span,
            "debug-capture",
        ));
        Some((owner, parameter))
    }

    fn branch_owner_at(&self, offset: usize) -> Option<NodeId> {
        self.branch_procedures
            .iter()
            .copied()
            .filter(|procedure| {
                self.source.role(*procedure, "body").is_some_and(|body| {
                    let span = self.source.node(body).span;
                    span.start <= offset && offset < span.end
                })
            })
            .min_by_key(|procedure| self.source.node(*procedure).span.len())
    }

    fn location_row(
        &self,
        emitted: &Emitted,
        offset: usize,
        line: usize,
        column: usize,
        end_column: usize,
        point: bool,
        source_offset: Option<usize>,
    ) -> Option<LocationRow> {
        let origin = emitted.lookup(offset, 1)?;
        if origin.file != self.source.path.to_string_lossy() {
            return None;
        }
        let offset = source_offset.unwrap_or(origin.span.start);
        self.branch_owner_at(offset)?;
        let (source_line, source_column) = self.source.rune_position(offset);
        Some(LocationRow {
            line: self.source_number(line),
            column: self.source_number(column),
            end_column: if point { 0 } else { end_column },
            source_line: self.source_number(source_line),
            source_column: self.source_number(source_column),
            forwarded: origin.kind == "forwarded-branch" && source_offset.is_none(),
            exact: origin.exact && !point && source_offset.is_none(),
        })
    }

    pub(super) fn finish_branch_locations(&mut self, mut emitted: Emitted) -> Emitted {
        if self.branch_procedures.is_empty() {
            return emitted;
        }
        let starts: Vec<_> = std::iter::once(0)
            .chain(
                emitted
                    .text
                    .bytes()
                    .enumerate()
                    .filter_map(|(index, byte)| (byte == b'\n').then_some(index + 1)),
            )
            .collect();
        let position = |offset: usize| {
            let row = starts
                .partition_point(|start| *start <= offset)
                .saturating_sub(1);
            (
                row + 1,
                emitted.text[starts[row]..offset].chars().count() + 1,
            )
        };
        let mut rows = vec![];
        let endpoints = self.branch_expression_endpoints(&emitted);
        if self.source_mode() == "obfuscated" {
            // Obfuscation destroys column intervals. Record native token starts
            // only for procedures that use the directive, using the existing
            // native-token scanner rather than adding a parser subprocess.
            for token in crate::diagnosticcleanup::tokens(&emitted.text) {
                let offset = token.as_ptr() as usize - emitted.text.as_ptr() as usize;
                let (line, column) = position(offset);
                if let Some(row) = self.location_row(
                    &emitted,
                    offset,
                    line,
                    column,
                    0,
                    true,
                    endpoints.get(&offset).copied(),
                ) {
                    rows.push(row);
                }
            }
        } else {
            let boundaries: std::collections::BTreeSet<_> = endpoints
                .keys()
                .flat_map(|offset| {
                    [
                        *offset,
                        *offset
                            + emitted.text[*offset..]
                                .chars()
                                .next()
                                .map(char::len_utf8)
                                .unwrap_or(0),
                    ]
                })
                .collect();
            for segment in &emitted.segments {
                let mut cursor = segment.start;
                while cursor < segment.end {
                    let (line, column) = position(cursor);
                    let mut stop = segment
                        .end
                        .min(starts.get(line).copied().unwrap_or(emitted.text.len()));
                    if let Some(boundary) = boundaries.range((Excluded(cursor), Unbounded)).next() {
                        stop = stop.min(*boundary);
                    }
                    let end_column = column + emitted.text[cursor..stop].chars().count();
                    if let Some(row) = self.location_row(
                        &emitted,
                        cursor,
                        line,
                        column,
                        end_column,
                        false,
                        endpoints.get(&cursor).copied(),
                    ) {
                        rows.push(row);
                    }
                    cursor = stop;
                }
            }
        }
        rows.sort_by_key(|row| (row.line, row.column));
        let runtime = format!("{}source_runtime", self.prefix);
        let row_type = format!("{}Branch_Location_Row", self.prefix);
        let table = format!("{}branch_locations", self.prefix);
        let mapper = format!("{}map_branch_location", self.prefix);
        let integer = self.native("int");
        let i32_type = self.native("i32");
        let boolean = self.native("bool");
        let string = self.native("string");
        let length = self.native("len");
        let file = self.source_string(&self.source.path.to_string_lossy(), "F");
        let mut footer = format!(
            r#"
@(private="file")
{row_type} :: struct {{
    generated_line, generated_column, end_column: {integer},
    source_line, source_column: {i32_type},
    exact, forwarded: {boolean},
}}
@(private="file", rodata)
{table} := []{row_type}{{
"#
        );
        for row in rows {
            footer.push_str(&format!(
                "{{{}, {}, {}, {}, {}, {}, {}}},\n",
                row.line, row.column, row.end_column, row.source_line, row.source_column, row.exact, row.forwarded
            ));
        }
        footer.push_str(&format!(r#"}}
@(private="file")
{mapper} :: #force_inline proc "contextless"(loc: {runtime}.Source_Code_Location, procedure: {string}, forwarded: {runtime}.Source_Code_Location = {{}}) -> {runtime}.Source_Code_Location {{
    low, high := 0, {length}({table})
    for low < high {{
        middle := low + (high-low)/2
        row := {table}[middle]
        if row.generated_line < {integer}(loc.line) || row.generated_line == {integer}(loc.line) && row.generated_column <= {integer}(loc.column) {{
            low = middle+1
        }} else {{ high = middle }}
    }}
    index := low-1
    if index >= 0 {{
        row := {table}[index]
        if row.generated_line == {integer}(loc.line) && row.generated_column <= {integer}(loc.column) &&
            (row.end_column == 0 && row.generated_column == {integer}(loc.column) || {integer}(loc.column) < row.end_column) {{
            if row.forwarded && forwarded.line != 0 {{
                actual := forwarded
                actual.procedure = procedure
                return actual
            }}
            result := loc
            result.file_path = {file}
            result.line = row.source_line
            result.column = row.source_column
            result.procedure = procedure
            if row.exact {{ result.column += {i32_type}({integer}(loc.column)-row.generated_column) }}
            return result
        }}
    }}
    return loc
}}
"#, file=json!(file)));
        // Native vet policies also inspect the generated mapping helper.
        let footer = footer.split_inclusive('\n').map(|line| {
            let indentation = line.bytes().take_while(|byte| *byte == b' ').count() / 4;
            format!("{}{}", "\t".repeat(indentation), &line[indentation * 4..])
        }).collect::<String>();
        let appended = self
            .gen(footer, Span::new(0, 0), "source-location-support")
            .finish();
        let offset = emitted.text.len();
        emitted.text.push_str(&appended.text);
        emitted
            .segments
            .extend(appended.segments.into_iter().map(|mut segment| {
                segment.start += offset;
                segment.end += offset;
                segment
            }));
        emitted
    }

    fn branch_expression_endpoints(&self, emitted: &Emitted) -> BTreeMap<usize, usize> {
        let mut endpoints = BTreeMap::new();
        let mut expansions = emitted.expansions.iter().collect::<Vec<_>>();
        // An enclosing expression owns a shared final token.
        expansions.sort_by_key(|(_, _, origin)| origin.span.len());
        for (start, end, origin) in expansions {
            if origin.file != self.source.path.to_string_lossy()
                || self.branch_owner_at(origin.span.start).is_none()
            {
                continue;
            }
            let raw = &emitted.text[*start..*end];
            let Some(token) = crate::diagnosticcleanup::tokens(raw).last().copied() else {
                continue;
            };
            let offset = token.as_ptr() as usize - emitted.text.as_ptr() as usize;
            let source_end = self
                .source
                .at(origin.span, NodeId(0))
                .map(|node| original_end_token(self.source, node))
                .unwrap_or(origin.span.start);
            endpoints.insert(offset, source_end);
        }
        endpoints
    }
}

fn original_end_token(source: &Source, id: NodeId) -> usize {
    let node = source.node(id);
    let child = match node.kind.as_str() {
        "Binary" => source.role(id, "right"),
        "Unary" | "Cast" | "AutoCast" | "ExpressionStatement" => source.role(id, "expr"),
        "Selector" | "ImplicitSelector" => source.role(id, "field"),
        "TypeAssertion" => source.role(id, "type"),
        "FieldValue" => source.role(id, "value"),
        "Ternary" | "WhenExpr" | "OrElse" => source.role(id, "y"),
        "Declaration" => source
            .group(id, "values")
            .last()
            .copied()
            .or_else(|| source.role(id, "type")),
        _ => None,
    };
    if let Some(child) = child {
        return original_end_token(source, child);
    }
    if matches!(
        node.kind.as_str(),
        "Ident" | "Implicit" | "Literal" | "Directive" | "Unsafe"
    ) {
        return node.span.start;
    }
    if matches!(
        node.kind.as_str(),
        "Call"
            | "Index"
            | "Slice"
            | "Paren"
            | "Compound"
            | "ProcedureGroup"
            | "Interpolation"
            | "Comprehension"
            | "SwitchExpr"
            | "CompileSwitchExpr"
    ) {
        return node.span.end.saturating_sub(1);
    }
    crate::diagnosticcleanup::tokens(source.text(id))
        .last()
        .map(|token| token.as_ptr() as usize - source.raw.as_ptr() as usize)
        .unwrap_or(node.span.start)
}

// An Odin or_return exits the nearest procedure. A compiler-created procedure
// must therefore return the status to its caller, which performs the original
// transfer. Keep the extra result out of helpers that have no such operand.
#[derive(Clone)]
pub(super) struct Transfer {
    root: NodeId,
    pub(super) site: NodeId,
    owner: NodeId,
    // A destination includes its label. The return channel, if present,
    // is first. Nested helpers use the outermost expression's numbering.
    routes: Vec<(String, NodeId)>,
    decoder: Option<String>,
    pub(super) optional: Option<String>,
}

impl Transfer {
    fn mixed(&self) -> bool {
        self.routes.len() > 1
    }

    fn success(&self, p: &str) -> String {
        if self.mixed() {
            "nil".into()
        } else {
            format!("(true when {p}meta.type_is_boolean({p}ExitStatus) else nil)")
        }
    }

    fn returns(&self) -> bool {
        self.routes[0].0 == "or_return"
    }

    pub(super) fn status_type(&self, p: &str) -> String {
        if self.mixed() {
            format!("{p}Exit({p}ExitStatus)")
        } else {
            format!("{p}ExitStatus")
        }
    }
}

#[derive(Default)]
pub(super) struct Transfers {
    pub(super) active: Vec<Option<Transfer>>,
    pub(super) calls: HashMap<String, Transfer>,
    locations: HashMap<NodeId, bool>,
}

impl Lower<'_, '_> {
    // Multiple native exits may share a single generated call. Preserve the
    // innermost failing operand for an enclosing defer. No runtime tracking
    // is needed without a branch directive or with a single exit site.
    fn exit_locations(&mut self, owner: NodeId) -> bool {
        if self.source_mode() == "none" || !self.source.raw.contains("#branch_location") {
            return false;
        }
        let Some(body) = self.source.role(owner, "body") else {
            return false;
        };
        let s = self.source;
        let needed = *self.transfers.locations.entry(owner).or_insert_with(|| {
            let mut count = 0;
            let mut directive = false;
            for child in s.descendants(body) {
                let node = s.node(child);
                match node.kind.as_str() {
                    "Directive" if s.names.get(node.name) == "branch_location" => {
                        directive |= active_procedure(s, child) == Some(owner);
                    }
                    "OrReturn" | "OrBranch" if active_procedure(s, child) == Some(owner) => count += 1,
                    _ => {}
                }
                if directive && count > 1 {
                    return true;
                }
            }
            false
        });
        if needed {
            let p = &self.prefix;
            let key = (body, p.clone(), format!("{p}exit_location"));
            if !self.helpers.contains_key(&key) {
                let runtime = format!("{p}source_runtime");
                self.modules.insert(runtime.clone(), "base:runtime".into());
                let decl = self.g(
                    format!("\n{p}exit_location: {runtime}.Source_Code_Location\n"),
                    body,
                );
                self.helpers.insert(key, decl);
            }
        }
        needed
    }

    pub(super) fn forward_location(
        &mut self,
        t: &Transfer,
        params: &mut Vec<String>,
        args: &mut Vec<Code>,
    ) -> Option<Code> {
        if !self.exit_locations(t.owner) {
            return None;
        }
        let p = &self.prefix;
        let nested = self.parent_transfer(t.owner).is_some();
        let slot = format!("{p}exit_pointer");
        params.insert(1, format!("{slot}: ^{p}source_runtime.Source_Code_Location"));
        args.insert(
            1,
            self.g(
                if nested {
                    slot.clone()
                } else {
                    format!("&{p}exit_location")
                },
                t.site,
            ),
        );
        // A loop transfer must not leak its site into the next iteration.
        // Only a failed helper contributes, and the deepest one writes first.
        let clear = if nested {
            String::new()
        } else {
            format!("{slot}^ = {{}}\n")
        };
        let success = t.success(p);
        Some(self.g(format!("{clear}defer {{ if {slot}.line == 0 && {p}exit_status != {success} {{ {slot}^ = {p}map_branch_location(#branch_location, \"\") }} }}\n"), t.site))
    }

    fn action(&self, site: NodeId) -> Option<String> {
        let s = self.source;
        if s.node(site).kind == "OrReturn" {
            return Some("or_return".to_owned());
        }
        let from = s.node(s.role(site, "expr")?).span.end;
        let text = s.slice(Span::new(from, s.node(site).span.end));
        Some(crate::diagnosticcleanup::tokens(text).join(" "))
    }

    pub(super) fn collect_transfer(&self, plan: &mut Option<Transfer>, root: NodeId, site: NodeId) {
        let Some(owner) = active_procedure(self.source, site) else {
            return;
        };
        if self.source.node(root).kind == "Procedure" || active_procedure(self.source, root) != Some(owner)
        {
            return;
        }
        let Some(action) = self.action(site) else { return };
        let t = plan.get_or_insert_with(|| Transfer {
            root,
            site,
            owner,
            routes: Vec::new(),
            decoder: None,
            optional: None,
        });
        if !t.routes.iter().any(|(r, _)| *r == action) {
            if action == "or_return" {
                t.routes.insert(0, (action, site));
            } else {
                t.routes.push((action, site));
            }
        }
    }

    fn parent_transfer(&self, owner: NodeId) -> Option<&Transfer> {
        self.transfers
            .active
            .last()?
            .as_ref()
            .filter(|x| x.owner == owner)
    }

    // Only mixed expressions need an envelope. nil is success. A non-nil
    // union carries one destination and, for or_return, the original error.
    // Keep the ordinary native status ABI on the single-destination path.
    pub(super) fn prepare_routes(&mut self, t: &mut Transfer, name: &str, arity: usize) {
        if let Some(parent) = self.parent_transfer(t.owner) {
            t.routes.clone_from(&parent.routes);
            return;
        }
        if !t.mixed() {
            return;
        }

        let boolean = self.native("bool");
        let integer = self.native("int");
        let p = &self.prefix;
        let key = (NodeId(0), p.clone(), format!("{p}Exit"));
        if !self.helpers.contains_key(&key) {
            let defs = format!(
                r#"
@(private="file")
{p}ExitData :: struct($R: typeid) {{ dest: {integer}, status: R }}
@(private="file")
{p}Exit :: union($R: typeid) {{ {p}ExitData(R) }}
"#
            );
            self.helpers.insert(key, self.g(defs, t.site));
        }
        // Flatten back to the original tuple plus one status per distinct
        // destination. Odin consumes the statuses from right to left.
        let decoder = format!("{name}_dispatch");
        let mut args = Vec::new();
        let mut results = Vec::new();
        let mut values = Vec::new();
        for i in 0..arity {
            args.push(format!("v{i}: $T{i}"));
            results.push(format!("T{i}"));
            values.push(format!("v{i}"));
        }
        args.push(format!("s: {p}Exit($R)"));
        let mut setup = format!("\tdata, failed := s.({p}ExitData(R))\n\tdest := failed ? data.dest : 0\n");
        for (i, (action, _)) in t.routes.iter().enumerate() {
            if action == "or_return" {
                setup.push_str(&format!("\tstatus: R\n\twhen {p}meta.type_is_boolean(R) {{ status = true }}\n\tif dest == 1 {{ status = data.status }}\n"));
                results.push("R".into());
                values.push("status".into());
            } else {
                results.push(boolean.clone());
                values.push(format!("dest != {}", i + 1));
            }
        }
        let code = format!("\n@(private=\"file\")\n{decoder} :: #force_inline proc \"contextless\"({}) -> ({}) {{\n{setup}\treturn {}\n}}\n",
            args.join(", "), results.join(", "), values.join(", "));
        self.helpers
            .insert((NodeId(0), p.clone(), decoder.clone()), self.g(code, t.site));
        t.decoder = Some(decoder);
    }

    pub(super) fn transfer_type(&mut self, t: &Transfer) -> Result<Code> {
        if self.parent_transfer(t.owner).is_some() {
            return Ok(self.g(format!("{}ExitStatus", self.prefix), t.site));
        }
        if t.returns() {
            let sig = self.role(t.owner, "type")?;
            if let Some((name, ty)) = self.resolver.fields(self.reference(sig), "results").last() {
                if let Some(ty) = ty {
                    return self.render(ty.node, None, false);
                }
                if !name.is_empty() && name != "_" {
                    let query = self.native("type_of");
                    return Ok(self.g(format!("{query}({name})"), t.site));
                }
            }
        }
        let boolean = self.native("bool");
        Ok(self.g(boolean, t.site))
    }

    pub(super) fn transfer_operand(
        &mut self,
        id: NodeId,
        hint: Option<Hint>,
        constant: bool,
    ) -> Result<Option<Code>> {
        let Some(Some(t)) = self.transfers.active.last() else {
            return Ok(None);
        };
        if active_procedure(self.source, id) != Some(t.owner) {
            return Ok(None);
        }
        if t.mixed() {
            let action = self
                .action(id)
                .ok_or_else(|| Error::new("Missing branch destination"))?;
            let route = t
                .routes
                .iter()
                .position(|(r, _)| *r == action)
                .ok_or_else(|| Error::new("Missing expression exit route"))?;
            return self
                .tagged_operand(id, route + 1, action == "or_return", hint, constant)
                .map(Some);
        }
        if self.source.node(id).kind == "OrReturn" {
            return Ok(None);
        }
        let expr = self.role(id, "expr")?;
        let call = self.unparen(expr);
        let mut operand = self.render(expr, hint, constant)?;
        // A loop needs a yes/no decision, irrespective of the status type
        // of each operand. Consume the call once, including an enum error
        // result, before forwarding a boolean through the helper stack.
        if self.source.node(call).kind == "Call" {
            if let Some(signature) = self.resolver.call_signature(self.reference(call)) {
                let n = self.resolver.fields(signature, "results").len();
                if n >= 2 {
                    let name = format!("{}loop_status_{n}", self.prefix);
                    let key = (self.helper_scope(id), self.prefix.clone(), name.clone());
                    if !self.helpers.contains_key(&key) {
                        let boolean = self.native("bool");
                        let names = (0..n - 1).map(|i| format!("v{i}")).collect::<Vec<_>>();
                        let types = (0..n - 1).map(|i| format!("T{i}")).collect::<Vec<_>>();
                        let args = names
                            .iter()
                            .zip(&types)
                            .map(|(v, ty)| format!("{v}: ${ty}"))
                            .collect::<Vec<_>>();
                        let code = self.g(format!(
                            "\n{name} :: #force_inline proc \"contextless\"({}, status: $E) -> ({}, {boolean}) {{\n\twhen {}meta.type_is_boolean(E) {{ return {}, {boolean}(status) }} else {{ return {}, status == nil }}\n}}\n",
                            args.join(", "), types.join(", "), self.prefix, names.join(", "), names.join(", "),
                        ), id);
                        self.helpers.insert(key, code);
                    }
                    operand = Code::concat([self.g(format!("{name}("), id), operand, self.g(")", id)]);
                }
            }
        }
        Ok(Some(Code::concat([operand, self.g(" or_return", id)])))
    }

    // Assignment context is important. Passing an operand as an argument
    // loses the optional status of map reads, assertions and #optional_ok
    // calls. Evaluate exactly once in a private frame and preserve its arity.
    fn tagged_operand(
        &mut self,
        id: NodeId,
        dest: usize,
        returning: bool,
        hint: Option<Hint>,
        constant: bool,
    ) -> Result<Code> {
        let operand = self.unparen(self.role(id, "expr")?);
        let count = (self.source.node(operand).kind == "Call")
            .then(|| self.resolver.call_signature(self.reference(operand)))
            .flatten()
            .map(|sig| {
                self.resolver
                    .fields(sig, "results")
                    .len()
                    .saturating_sub(1)
                    .max(1)
            })
            .unwrap_or(1);
        let mut types = Vec::new();
        let module = self.module("optional");
        if count == 1 {
            let query = self.native("type_of");
            self.querying += 1;
            let witness = self.render(operand, None, false);
            self.querying -= 1;
            types.push(Code::concat([
                self.g(format!("{query}("), id),
                witness?,
                self.g(
                    format!(" or_else {module}.failure_contextless(false,\"\",{{}}))"),
                    id,
                ),
            ]));
        } else {
            let sig = self.call_type_query(operand)?;
            for i in 0..count {
                types.push(Code::concat([
                    self.g(format!("{}meta.type_proc_return_type(", self.prefix), id),
                    sig.clone(),
                    self.g(format!(", {i})"), id),
                ]));
            }
        }
        let kind = format!("tuple:{count}");
        let (name, mut args) = self.closed(id, "exit_operand", Some(&kind), |this| {
            let expr = this.render(operand, hint, constant)?;
            let p = &this.prefix;
            let values = (0..count)
                .map(|i| format!("{p}part_{i}"))
                .collect::<Vec<_>>()
                .join(", ");
            // A failed optional may leave its ordinary results unspecified.
            // Use the helper's zeroed named results on this path.
            let empty = (0..count)
                .map(|i| format!("{p}exit_value_{i}"))
                .collect::<Vec<_>>()
                .join(", ");
            let payload = if returning {
                format!(", status={p}flag")
            } else {
                String::new()
            };
            let check = format!(
                r#"
if {module}.succeeded({p}flag) {{ return {values}, nil }}
return {empty}, {p}ExitData({p}ExitStatus){{dest={dest}{payload}}}"#
            );
            Ok(Code::concat([
                this.g(format!("{values}, {p}flag := "), id),
                expr,
                this.g(check, id),
            ]))
        })?;
        args.extend(types);
        Ok(self.helper_call(id, &name, args))
    }

    pub(super) fn has_transfer(&self, root: NodeId) -> bool {
        self.transfers
            .active
            .last()
            .and_then(Option::as_ref)
            .is_some_and(|t| t.root == root)
    }

    pub(super) fn transfer_success(&self, root: NodeId) -> Option<Code> {
        let t = self.transfers.active.last()?.as_ref()?;
        if t.root != root {
            return None;
        }
        let value = if t.mixed() {
            "nil".to_owned()
        } else {
            let p = &self.prefix;
            format!("(true when {p}meta.type_is_boolean({p}ExitStatus) else {p}exit_status)")
        };
        Some(self.g(value, t.site))
    }

    pub(super) fn transfer_tail(&self, id: NodeId) -> Option<Code> {
        self.transfer_success(id)
            .map(|s| Code::concat([self.g(", ", id), s]))
    }

    pub(super) fn forward_transfer(&self, name: &str, call: Code) -> Code {
        let Some(t) = self.transfers.calls.get(name) else {
            return call;
        };
        let value = if let Some(decoder) = &t.decoder {
            let forward =
                |text: String, site| self.gen(text, self.source.node(site).span, "forwarded-branch");
            let mut code =
                Code::concat([forward(format!("{decoder}("), t.site), call, self.g(")", t.site)]);
            for (action, site) in t.routes.iter().rev() {
                code = Code::concat([
                    forward("(".into(), *site),
                    code,
                    self.g(format!(" {action})"), *site),
                ]);
            }
            code
        } else {
            let action = if self.parent_transfer(t.owner).is_some() {
                "or_return"
            } else {
                &t.routes[0].0
            };
            Code::concat([self.g("(", t.site), call, self.g(format!(" {action})"), t.site)])
        };
        if let Some(wrapper) = &t.optional {
            Code::concat([self.g(format!("{wrapper}("), t.root), value, self.g(")", t.root)])
        } else {
            value
        }
    }
}
