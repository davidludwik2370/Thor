//! Storage that cannot carry a dynamic reference. Follow resolved declarations,
//! including aliases, with one bounded work budget per check.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum Scalar {
    Int(i32),
    Bool(bool),
    OpaqueNumber,
    InlineArray,
    OwnedSequence,
    OwnedString,
    Record(Ref),
    Text,
    Big,
}
pub(super) type Folded = HashMap<Ref, Scalar>;

// Only use values the compiler actually substituted into this build.
// A runtime call, mutable initializer or owned result still needs its own
// proof. Keep the concrete interpreter's integer range and exact native type.
pub(super) fn folded_scalars(project: &Project, r: &mut Resolver<'_>) -> Folded {
    use crate::semantics::Type;
    let mut out = Folded::new();
    let mut remaining_elements = WORK_LIMIT;
    for (&at, packet) in project.evaluated.iter().take(WORK_LIMIT) {
        let s = &r.sources[at.file];
        let n = s.node(at.node);
        // These packets contain canonical digits, never a borrowed runtime header.
        if matches!(packet["kind"].as_str(),Some("big_integer" | "big_rational")) {
            out.insert(at, Scalar::Big);
            continue;
        }
        // A constant comprehension is emitted as an inline fixed array.
        // Inspect the compiler's packet, never execute the producer here.
        if n.kind == "Comprehension" && packet["kind"] == "sequence"
            && s.role(at.node,"type").is_none() && s.role(at.node,"key").is_none()
            && n.parent.is_some_and(|id| {
                let d = s.node(id);
                d.kind == "Declaration" && !d.mutable && !d.immutable
                    && s.group(id, "values") == [at.node] && s.group(id, "names").len() == 1
            })
        {
            if let Some(items) = packet["values"].as_array().filter(|v| v.len() <= remaining_elements) {
                remaining_elements -= items.len();
                if items.iter().all(|v| matches!(v["kind"].as_str(), Some("integer"|"float"|"bool"))) {
                    out.insert(at, Scalar::InlineArray);
                }
            }
            continue;
        }
        if !matches!(n.kind.as_str(), "Run" | "Call") {
            continue;
        }
        let Some(id) = n.parent else { continue };
        let decl = s.node(id);
        // Keep a numeric cast opaque to the concrete interpreter. Its
        // operand has already been replaced by canonical data in this build.
        if n.kind=="Run" && decl.kind=="Call" && s.group(id,"args")==[at.node]
            && matches!(packet["kind"].as_str(),Some("float"|"integer"))
            && s.role(id,"callee").is_some_and(|node|number(r,Ref{node,..at})) {
            out.insert(Ref{node:id,..at},Scalar::OpaqueNumber);
            continue;
        }
        if n.kind=="Run" && decl.kind=="Declaration" && (decl.mutable || decl.immutable)
            && s.group(id,"values")==[at.node] {
            match packet["kind"].as_str() {
                Some("record") => if let Type::Struct(def)=r.type_of(at){out.insert(at,Scalar::Record(def));},
                Some("sequence") => {out.insert(at,Scalar::OwnedSequence);},
                Some("string") if matches!(r.type_of(at), Type::String {name,..} if name=="string") => {out.insert(at,Scalar::OwnedString);},
                _ => {}
            }
            continue;
        }
        // The selected constant may itself be a folded invocation. Do not
        // treat calls in other arms as executed or infer a particular value.
        if decl.kind=="CompileSwitchExpr" && matches!(packet["kind"].as_str(),Some("integer"|"bool"|"float")) {
            out.insert(at,Scalar::OpaqueNumber);
            continue;
        }
        if decl.kind != "Declaration" || decl.mutable || decl.immutable
            || !decl.parent.is_some_and(|p| s.node(p).kind == "File")
            || !s.group(id, "attributes").is_empty() || s.role(id, "type").is_some()
            || s.group(id, "names").len() != 1 || s.group(id, "values") != [at.node]
        {
            continue;
        }
        let value = match (r.type_of(at), packet["kind"].as_str()) {
            (Type::Scalar { name, .. }, Some("integer")) if name == "int" => packet["value"].as_str().and_then(|n| n.parse().ok()).map(Scalar::Int),
            (Type::Scalar { name, .. }, Some("bool")) if name == "bool" => packet["value"].as_bool().map(Scalar::Bool),
            (Type::Scalar { name, .. }, Some("float")) if matches!(name.as_str(), "f32" | "f64") => Some(Scalar::OpaqueNumber),
            (Type::Struct(def) | Type::Record(def, _), Some("record")) => Some(Scalar::Record(def)),
            (Type::String { name, .. }, Some("string")) if name == "string" => Some(Scalar::Text),
            _ => None,
        };
        if let Some(value) = value {
            out.insert(at, value);
        }
    }
    out
}

pub(super) fn number(r: &Resolver<'_>, at: Ref) -> bool {
    let s = &r.sources[at.file];
    let name = s.text(at.node);
    matches!(
        name,
        "bool"
            | "int"
            | "uint"
            | "byte"
            | "rune"
            | "i8"
            | "u8"
            | "i16"
            | "u16"
            | "i32"
            | "u32"
            | "i64"
            | "u64"
            | "f32"
            | "f64"
    ) && r.native_builtin(at, name)
}

pub(super) fn constant(r: &Resolver<'_>, at: Ref) -> Option<Ref> {
    let s = &r.sources[at.file];
    if s.node(at.node).kind != "Ident" {
        return None;
    }
    let sym = &r.symbols[r.lookup(at, s.text(at.node))?];
    if !sym.constant || sym.immutable || sym.parameter || sym.result {
        return None;
    }
    Some(Ref {
        file: sym.reference.file,
        node: sym.value?,
    })
}

/// Follow type names without traversing fields: a recursive field is an edge,
/// not another definition to expand. Charge each hop to the caller's budget.
pub(super) fn record_type<E>(
    r: &Resolver<'_>, mut ty: Ref, mut depth: usize,
    mut step: impl FnMut(Ref, usize) -> Result<(), E>,
) -> Result<Option<Ref>, E> {
    loop {
        step(ty, depth)?;
        if r.sources[ty.file].node(ty.node).kind == "StructType" {
            return Ok(Some(ty));
        }
        let Some(target) = constant(r, ty) else { return Ok(None) };
        ty = target;
        depth += 1;
    }
}

/// Recognize only procedure types or fixed arrays of them. Resolve aliases
/// with the enclosing structural or execution proof's existing budget.
pub(super) fn callback_shape<E>(
    r: &Resolver<'_>, mut at: Ref, mut depth: usize,
    mut step: impl FnMut(Ref, usize) -> Result<(), E>,
) -> Result<Option<(Ref, Option<Ref>)>, E> {
    let mut array = None;
    loop {
        let s = &r.sources[at.file];
        match s.node(at.node).kind.as_str() {
            "ProcedureType" => return Ok(Some((at, array))),
            "ArrayType" if array.is_none() && s.node(at.node).op.is_empty()
                && s.role(at.node,"len").is_some() => {
                array=Some(at);
                let Some(node)=s.role(at.node,"elem") else {return Ok(None)};
                at=Ref {node,..at};
            }
            "Ident" => {
                let Some(next)=constant(r,at) else {return Ok(None)};
                at=next;
            }
            _ => return Ok(None),
        }
        depth+=1;
        step(at,depth)?;
    }
}

/// Closed, non-evaluating type syntax. The outer slice can contain scalar
/// elements or zero-initialized slice/dynamic-array headers for scalar rows.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Elements { Integers, Bytes, Plain, Strings, Slices, DynamicRows, Pointers, Records(Ref) }
impl Elements {
    pub(super) fn flat(self) -> bool {
        matches!(self, Self::Integers | Self::Bytes | Self::Plain)
    }
}
pub(super) fn slice_rows(r: &Resolver<'_>, at: Ref) -> Option<Elements> {
    let s = &r.sources[at.file];
    let mut t = at.node;
    let mut elements=Elements::Integers;
    for layer in 0..=2 {
        let n = s.node(t);
        if n.kind == "Ident" {
            let e = Ref {node:t,..at};
            if layer == 1 && r.native_builtin(e, "string") {
                // Zero-initialized headers only. The execution model must not
                // accept an arbitrary user-owned string as an element.
                return Some(Elements::Strings);
            }
            if layer == 1 && number(r, e) {
                return Some(if r.native_builtin(e, "int") || r.native_builtin(e, "rune") {
                    Elements::Integers
                } else if r.native_builtin(e, "u8") || r.native_builtin(e, "byte") {
                    Elements::Bytes
                } else {
                    Elements::Plain
                });
            }
            return (layer == 2 && (r.native_builtin(e,"int") || r.native_builtin(e,"rune"))).then_some(elements);
        }
        if !n.op.is_empty() || !(n.kind=="ArrayType" && s.role(t,"len").is_none()
            || n.kind=="DynamicArrayType" && layer==1 && s.role(t,"capacity").is_none()) { return None; }
        if layer==1 {elements=if n.kind=="DynamicArrayType"{Elements::DynamicRows}else{Elements::Slices};}
        t=s.role(t,"elem")?;
    }
    None
}

pub(super) fn ray_color(name: &str) -> bool {
    matches!(
        name,
        "BLACK"
            | "WHITE"
            | "DARKGREEN"
            | "BLUE"
            | "PURPLE"
            | "RED"
            | "ORANGE"
            | "GREEN"
            | "PINK"
            | "SKYBLUE"
            | "YELLOW"
            | "GRAY"
            | "LIGHTGRAY"
            | "DARKBLUE"
            | "RAYWHITE"
    )
}

pub(super) const WORK_LIMIT: usize = 4096;
pub(super) const NESTING_LIMIT: usize = 80;

// Most projects finish the structural proof using syntax alone. Resolve
// instantiated storage layouts on demand and reuse the prepared syntax index.
struct Layouts<'s> {
    resolver: Resolver<'s>,
    inline: HashMap<crate::semantics::Type, bool>,
}

pub(super) struct Shapes<'a, 's> {
    r: &'a Resolver<'s>,
    folded: &'a Folded,
    layouts: Option<Box<Layouts<'s>>>,
    remaining: usize,
    pub(super) exhausted: Option<(Ref, Limit)>,
    big_constants: HashMap<Ref, Option<bool>>,
    plain: HashMap<Ref, bool>,
    literals: HashMap<Ref, bool>,
    integers: HashMap<Ref, i128>,
    tables: HashMap<Ref, bool>,
    procedures: HashMap<usize, Option<Ref>>,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum ClockOrRand {
    Now,
    Since,
    Milliseconds,
    Int63Max,
    IntMax,
    RandomScalar,
    IntRange,
}
impl ClockOrRand {
    pub(super) fn arity(self) -> usize {
        match self {
            Self::Now | Self::RandomScalar => 0,
            Self::IntRange => 2,
            _ => 1,
        }
    }
}

impl<'a, 's> Shapes<'a, 's> {
    pub(super) fn new(r: &'a Resolver<'s>, folded: &'a Folded) -> Self {
        Self {
            r,
            folded,
            layouts: None,
            remaining: WORK_LIMIT,
            exhausted: None,
            big_constants: HashMap::new(),
            plain: HashMap::new(),
            literals: HashMap::new(),
            integers: HashMap::new(),
            tables: HashMap::new(),
            procedures: HashMap::new(),
        }
    }

    // A subsidiary proof can own its type caches without resetting the
    // enclosing traversal's work or depth limit.
    pub(super) fn subproof(&self) -> Self {
        Self { remaining: self.remaining, exhausted: self.exhausted, ..Self::new(self.r, self.folded) }
    }

    pub(super) fn charge(&mut self, other: &Shapes<'_, '_>) {
        self.remaining = self.remaining.min(other.remaining);
        self.exhausted = self.exhausted.or(other.exhausted);
    }

    pub(super) fn step(&mut self, at: Ref, depth: usize) -> bool {
        if self.remaining == 0 {
            self.exhausted.get_or_insert((
                at,
                Limit::StructuralSteps,
            ));
            return false;
        }
        if depth > NESTING_LIMIT {
            self.exhausted.get_or_insert((
                at,
                Limit::StructuralDepth,
            ));
            return false;
        }
        self.remaining -= 1;
        true
    }

    /// Exact, untyped integer arithmetic for range preconditions. Keep typed
    /// conversions and runtime bindings out: their width can change the result.
    pub(super) fn untyped_integer(&mut self, at: Ref, depth: usize) -> Option<i128> {
        if !self.step(at, depth) {
            return None;
        }
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |key| s.role(at.node, key).map(|node| Ref { node, ..at });
        match n.kind.as_str() {
            "Literal" if n.op == "integer" => self.r.constant_int(at),
            "Ident" => {
                let sym = &self.r.symbols[self.r.symbol(at)?];
                if !sym.constant || sym.immutable || sym.parameter || sym.result || sym.annotation.is_some() {
                    return None;
                }
                let rhs = Ref {
                    node: sym.value?,
                    ..sym.reference
                };
                if let Some(n) = self.integers.get(&rhs) {
                    return Some(*n);
                }
                let result = self.untyped_integer(rhs, depth + 1)?;
                self.integers.insert(rhs, result);
                Some(result)
            }
            "Paren" => self.untyped_integer(child("expr")?, depth + 1),
            "Unary" => {
                let v = self.untyped_integer(child("expr")?, depth + 1)?;
                match n.op.as_str() {
                    "+" => Some(v),
                    "-" => v.checked_neg(),
                    _ => None,
                }
            }
            "Binary" => {
                let a = self.untyped_integer(child("left")?, depth + 1)?;
                let b = self.untyped_integer(child("right")?, depth + 1)?;
                match n.op.as_str() {
                    "+" => a.checked_add(b),
                    "-" => a.checked_sub(b),
                    "*" => a.checked_mul(b),
                    "/" => a.checked_div(b),
                    "%" => a.checked_rem(b),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    // The startup pass already visited both the aggregate type and every
    // initializer. Only reuse its successful proof for an inferred value.
    pub(super) fn literal_aggregate(&self, decl: Ref) -> bool {
        let s = &self.r.sources[decl.file];
        matches!(s.group(decl.node, "values"), [v] if
            s.node(*v).kind == "Compound" && self.literals.get(&Ref { node: *v, ..decl }) == Some(&true))
            && s.role(decl.node, "type").is_none()
            && s.group(decl.node, "names").len() == 1
    }

    // Some(false) denotes a native literal operand. Only expressions with
    // a logical-number component establish an independent numeric constant.
    pub(super) fn constant_number(&mut self, at: Ref, depth: usize) -> Option<bool> {
        if self.folded_number(at) { return Some(true); }
        if let Some(hit)=self.big_constants.get(&at) {return *hit;}
        if !self.step(at,depth) {return None;}
        let s=&self.r.sources[at.file];
        let n=s.node(at.node);
        let child=|node|Ref{node,..at};
        let result=match n.kind.as_str() {
            "Literal" if matches!(n.op.as_str(),"integer"|"float") => Some(false),
            "Ident" => self.constant_number(constant(self.r,at)?,depth+1),
            "Paren"|"Unary" if n.kind=="Paren" || matches!(n.op.as_str(),"-"|"+"|"~") =>
                self.constant_number(child(s.role(at.node,"expr")?),depth+1),
            "Binary" if matches!(n.op.as_str(),"+"|"-"|"*"|"/"|"%"|"%%"|"**"|"&"|"|"|"~"|"&~"|"<<"|">>") => {
                let left=self.constant_number(child(s.role(at.node,"left")?),depth+1)?;
                let right=self.constant_number(child(s.role(at.node,"right")?),depth+1)?;
                Some(left || right)
            }
            "Call" if self.r.logical_type(child(s.role(at.node,"callee")?)).is_some() => {
                let args=s.group(at.node,"args");
                ((1..=2).contains(&args.len()) && args.iter().all(|&v|
                    self.constant_number(child(v),depth+1).is_some())).then_some(true)
            }
            _=>None,
        };
        self.big_constants.insert(at,result);
        result
    }

    pub(super) fn folded_string(&self, at:Ref)->bool{
        matches!(self.folded.get(&at),Some(Scalar::OwnedString))
    }
    pub(super) fn folded_sequence(&self, at: Ref) -> bool {
        matches!(self.folded.get(&at),Some(Scalar::OwnedSequence))
    }
    pub(super) fn folded_record(&self, at: Ref) -> Option<Ref> {
        match self.folded.get(&at) {
            Some(Scalar::Record(def)) => Some(*def),
            _ => None,
        }
    }

    pub(super) fn folded_number(&self, at:Ref) -> bool {
        matches!(self.folded.get(&at),Some(Scalar::Big))
    }
    fn layouts(&mut self) -> &mut Layouts<'s> {
        self.layouts.get_or_insert_with(|| {
            Box::new(Layouts {
                resolver: Resolver::with_index(self.r.sources, &self.r.flags, Some(&self.r.syntax_index())),
                inline: HashMap::new(),
            })
        }).as_mut()
    }

    pub(super) fn permutation_inputs(&mut self, proc:Ref, at:Ref)->Option<(Ref,Option<Ref>)> {
        let plans=self.layouts().resolver.call_plans(at,&Default::default());
        let [plan]=plans.as_slice() else {return None};
        let [data,callback]=plan.arguments.as_slice() else {return None};
        if plan.procedure!=proc || plan.bindings.is_empty() || data.len()!=1 || callback.len()>1
            || data[0].file!=at.file {return None;}
        Some((data[0],callback.first().copied()))
    }

    pub(super) fn specialization(&mut self, proc: Ref, at: Ref) -> Option<crate::semantics::Substitutions> {
        self.specialization_in(proc, at, None)
    }

    pub(super) fn specialization_in(&mut self, proc: Ref, at: Ref, context: Option<&crate::semantics::Substitutions>) -> Option<crate::semantics::Substitutions> {
        let plans = self.layouts().resolver.call_plans(at, context.unwrap_or(&Default::default()));
        let [plan] = plans.as_slice() else { return None };
        (plan.procedure == proc && !plan.bindings.is_empty()).then(|| plan.bindings.clone())
    }

    pub(super) fn callback_bindings(
        &mut self,
        signature: Ref,
        target: Ref,
        context: &crate::semantics::Substitutions,
    ) -> Option<crate::semantics::Substitutions> {
        let r = &mut self.layouts().resolver;
        let inputs = r
            .fields(signature, "params")
            .into_iter()
            .map(|(_, ty)| ty.map(|t| r.specialized_type(t, context)))
            .collect::<Option<Vec<_>>>()?;
        Some(r.parameter_bindings(target, &inputs))
    }

    pub(super) fn resolved_inline(&mut self, at: Ref, expected_record: Option<Ref>, depth: usize) -> bool {
        self.layouts();
        let mut layouts = self.layouts.take().unwrap();
        let typ = layouts.resolver.type_of(at);
        let correct_record = expected_record.is_none_or(
            |decl| matches!(typ.storage_shape(), crate::semantics::Type::Record(owner, _) if *owner == decl),
        );
        let ok = correct_record
            && layouts
                .resolver
                .inline_storage(&typ, &mut layouts.inline, depth, &mut |d| self.step(at, d));
        self.layouts = Some(layouts);
        ok
    }

    fn plain_record_application(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let Some(owner) = s
            .role(at.node, "callee")
            .and_then(|node| constant(self.r, Ref { node, ..at }))
        else {
            return false;
        };
        let record = &self.r.sources[owner.file];
        if record.node(owner.node).kind != "StructType"
            || record.role(owner.node, "params").is_none()
            || has_directive(record.text(owner.node), &[])
        {
            return false;
        }
        record.role(owner.node, "fields").is_some_and(|fields| {
            record.node(fields).children.iter().all(|f| {
                self.step(Ref { node: *f, ..owner }, depth + 1)
                    && ((record.node(*f).kind == "Other" && comment_group(record, *f))
                        || record.node(*f).kind == "Field"
                            && record.role(*f, "type").is_some()
                            && !record.group(*f, "names").is_empty()
                            && record.role(*f, "default").is_none()
                            && record.group(*f, "attributes").is_empty())
            })
        }) && s.group(at.node, "args").iter().all(|n| {
            let arg = Ref { node: *n, ..at };
            self.plain(arg, depth + 1) || self.untyped_integer(arg, depth + 1).is_some()
        }) && self.resolved_inline(at, Some(owner), depth + 1)
    }

    pub(super) fn plain(&mut self, at: Ref, depth: usize) -> bool {
        if let Some(ok) = self.plain.get(&at) {
            return *ok;
        }
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |node| Ref { node, ..at };
        let ok = match n.kind.as_str() {
            "Call" if s.role(at.node,"callee").is_some_and(|c|self.r.native_builtin(child(c),"Maybe")) =>
                matches!(s.group(at.node,"args"),[t] if self.plain(child(*t),depth+1)),
            "Call" if crate::resulttypes::is_query(self.r, at) => {
                // Rely only on a declared numeric slot, never an inferred
                // overload or the printed name of a callback or SDK handle.
                crate::resulttypes::expression(self.r, at).is_some_and(|call| {
                    let Some(head) = s.role(call.node, "callee") else { return false; };
                    let Some(target) = constant(self.r, child(head)) else { return false; };
                    let src = &self.r.sources[target.file];
                    if src.node(target.node).kind != "Procedure" { return false; }
                    let Some(node) = src.role(target.node,"type") else { return false; };
                    matches!(self.r.fields(Ref {node, ..target}, "results").as_slice(),
                        [(_, Some(ty))] if number(self.r, *ty))
                })
            }
            "Call" => self.plain_record_application(at, depth),
            "Ident" | "Selector"
                if matches!(s.text(at.node).rsplit('.').next(), Some("Time" | "Duration"))
                    && matches!(
                        self.r.library_member(at, "core:time").as_deref(),
                        Some("Time" | "Duration")
                    ) =>
            {
                true
            }
            // These pinned SDK types contain only inline numbers. In particular,
            // a Texture2D also has numeric fields but denotes an external owner.
            "Ident" | "Selector"
                if matches!(s.text(at.node).rsplit('.').next(), Some("Color" | "Vector2" | "Rectangle"))
                    && matches!(self.r.library_member(at, "vendor:raylib").as_deref(), Some("Color" | "Vector2" | "Rectangle")) => true,
            "Ident" => number(self.r, at) || constant(self.r, at).is_some_and(|v| self.plain(v, depth + 1))
                || !s.selections.is_empty() && self.r.symbol(at).is_some_and(|id| {
                    let sym=&self.r.symbols[id];
                    let src=&self.r.sources[sym.reference.file];
                    sym.constant && !sym.immutable && !src.shared_native && sym.reference.file!=at.file
                        && sym.value.is_some_and(|node| matches!(src.node(node).kind.as_str(), "StructType"|"EnumType")
                            && self.plain(Ref{node,..sym.reference},depth+1))
                }),
            // A project-qualified record has the same inline layout as the
            // resolved definition. Never infer this from an SDK handle's name.
            "Selector" if direct_name(self.r, at) => {
                s.role(at.node, "expr").is_some_and(|base| {
                    matches!(self.r.namespace_imports(at.file,s.text(base)),[path] if !path.contains(':'))
                }) && self.r.symbol(at).is_some_and(|id| {
                    let sym = &self.r.symbols[id];
                    let src = &self.r.sources[sym.reference.file];
                    sym.constant && !sym.immutable && sym.value.is_some_and(|v|
                        src.node(v).kind == "StructType" && self.plain(Ref{node:v,..sym.reference},depth+1))
                })
            }
            "DynamicArrayType" => {
                n.op.is_empty()
                    && s.role(at.node, "capacity")
                        .is_some_and(|v| self.literal(child(v), depth + 1))
                    && s.role(at.node, "elem").is_some_and(|v| self.plain(child(v), depth + 1))
            }
            "DistinctType" => s.role(at.node, "type").is_some_and(|v| self.plain(child(v), depth + 1)),
            "EnumType" => true,
            "BitSetType" => s.role(at.node, "elem").is_some_and(|v| self.plain(child(v), depth + 1)),
            "UnionType" => {
                s.role(at.node, "params").is_none()
                    && !has_directive(s.text(at.node), &[])
                    && s.group(at.node, "variants")
                        .iter()
                        .all(|v| self.plain(child(*v), depth + 1))
            }
            "ArrayType" => {
                n.op.is_empty()
                    && s.role(at.node, "len")
                        .is_some_and(|v| s.text(v) == "?" || self.literal(child(v), depth + 1) || self.plain(child(v), depth + 1))
                    && s.role(at.node, "elem").is_some_and(|v| self.plain(child(v), depth + 1))
            }
            "StructType" => {
                !has_directive(s.text(at.node), &[])
                    && s.role(at.node, "params").is_none()
                    && s.role(at.node, "fields").is_some_and(|fields| {
                        s.node(fields).children.iter().all(|f| {
                            (s.node(*f).kind == "Other" && comment_group(s, *f))
                                || s.node(*f).kind == "Field"
                                    && s.role(*f, "default").is_none()
                                    && s.group(*f, "attributes").is_empty()
                                    && s.role(*f, "type").is_some_and(|v| self.plain(child(v), depth + 1))
                        })
                    })
            }
            _ => false,
        };
        self.plain.insert(at, ok);
        ok
    }

    // No user code, borrowed storage, allocator, or executable initializer.
    pub(super) fn literal(&mut self, at: Ref, depth: usize) -> bool {
        if let Some(ok) = self.literals.get(&at) {
            return *ok;
        }
        let ok = self.check_literal(at, depth);
        self.literals.insert(at, ok);
        ok
    }

    fn check_literal(&mut self, at: Ref, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        if self.r.sources[at.file].node(at.node).kind=="Ident" {
            if let Some(v)=self.selected_slot(at,depth+1){return self.literal(v,depth+1);}
        }
        if let Some(value) = self.folded.get(&at) {
            return match *value {
                Scalar::OwnedSequence | Scalar::OwnedString | Scalar::Text | Scalar::Big => false, // A text borrow is never an inline number.
                Scalar::Record(def) => self.plain(def, depth + 1),
                _ => true,
            };
        }
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |node| Ref { node, ..at };
        match n.kind.as_str() {
            "Ident" | "Selector"
                if matches!(
                    s.text(at.node).rsplit('.').next(),
                    Some("TAU" | "PI" | "RAD_PER_DEG" | "DEG_PER_RAD")
                ) && matches!(
                    self.r.library_member(at, "core:math").as_deref(),
                    Some("TAU" | "PI" | "RAD_PER_DEG" | "DEG_PER_RAD")
                ) =>
            {
                true
            }
            "Ident" | "Selector"
                if s.text(at.node).rsplit('.').next() == Some("Second")
                    && self.r.library_member(at, "core:time").as_deref() == Some("Second") =>
            {
                true
            }
            "Ident" | "Selector"
                if ray_color(s.text(at.node).rsplit('.').next().unwrap_or_default()) && matches!(
                    self.r.library_member(at, "vendor:raylib").as_deref(),
                    Some(name) if ray_color(name)
                ) =>
            {
                true
            }
            "Run" => s
                .role(at.node, "expr")
                .is_some_and(|v| self.numeric_initializer(child(v), depth + 1)),
            "Literal" => matches!(n.op.as_str(), "integer" | "float" | "rune"),
            "ImplicitSelector" => true,
            "Ident" => {
                self.r.native_builtin(at, "true")
                    || self.r.native_builtin(at, "false")
                    || self.r.symbol(at).is_some_and(|id| {
                        let sym = &self.r.symbols[id];
                        (sym.constant || sym.immutable)
                            && !sym.parameter
                            && !sym.result
                            && self.r.sources[sym.reference.file].node(sym.scope).kind == "File"
                            && sym.value.is_some_and(|v| {
                                self.literal(
                                    Ref {
                                        node: v,
                                        ..sym.reference
                                    },
                                    depth + 1,
                                )
                            })
                    })
                    || constant(self.r, at).is_some_and(|v| self.literal(v, depth + 1))
            }
            "Selector" => s
                .role(at.node, "expr")
                .and_then(|v| constant(self.r, child(v)))
                .is_some_and(|v| self.r.sources[v.file].node(v.node).kind == "EnumType"),
            "Unary" | "Paren" if n.kind == "Paren" || matches!(n.op.as_str(), "+" | "-" | "~" | "!") => s
                .role(at.node, "expr")
                .is_some_and(|v| self.literal(child(v), depth + 1)),
            "Call" if s.role(at.node, "callee").is_some_and(|c|
                s.node(c).kind == "Directive" && s.text(c) == "#config") => {
                // A configuration value has the type of its default. Never
                // use the default as its concrete value.
                matches!(s.group(at.node, "args"), [key, default]
                    if s.node(*key).kind == "Ident" && self.literal(child(*default), depth + 1))
            }
            "Binary" if s.thor && n.op=="++" => {
                // Fixed array concatenation has inline storage. Do not infer
                // that two concatenated slices have the same lifetime.
                self.concat(at, false, depth + 1)
            }
            "Binary" if s.thor && matches!(n.op.as_str(), "+" | "-" | "*" | "/" | "%" | "%%" |
                    "<<" | ">>" | "|" | "&" | "~" | "**") && s.role(at.node, "right")
                    .is_some_and(|v| s.node(v).kind == "Compound" && s.role(v, "type").is_none()) => {
                // Contextual fields inherit their type from a checked inline
                // aggregate. Visit every initializer, including nested fields.
                s.role(at.node, "left").is_some_and(|v| self.literal(child(v), depth + 1))
                    && s.role(at.node, "right").is_some_and(|v| self.table_element(child(v), depth + 1))
            }
            "Binary" => {
                matches!(
                    n.op.as_str(),
                    "+" | "-" | "*" | "/" | "%" | "<<" | ">>" | "|" | "&" | "~" | "**"
                ) && ["left", "right"]
                    .iter()
                    .all(|k| s.role(at.node, k).is_some_and(|v| self.literal(child(v), depth + 1)))
            }
            "Compound" => {
                s.role(at.node, "type").is_some_and(|v| self.plain(child(v), depth + 1))
                    && s.group(at.node, "elems")
                        .iter()
                        .all(|e| self.table_element(child(*e), depth + 1))
            }
            "FieldValue" => {
                s.role(at.node, "field").is_some_and(|v| {
                    matches!(s.node(v).kind.as_str(), "Ident" | "ImplicitSelector")
                        || s.node(v).kind == "Binary"
                            && matches!(s.node(v).op.as_str(), "..=" | "..<")
                            && ["left", "right"]
                                .iter()
                                .all(|k| s.role(v, k).is_some_and(|n| self.literal(child(n), depth + 1)))
                }) && s
                    .role(at.node, "value")
                    .is_some_and(|v| self.table_element(child(v), depth + 1))
            }
            _ => false,
        }
    }

    // Preserve storage kind across the complete constant concatenation.
    // A slice of static strings is read-only and cannot be treated as an
    // inline array or an owner. Resolve only genuine constants, never :>.
    pub(super) fn concat(&mut self, at: Ref, words: bool, depth: usize) -> bool {
        if !self.step(at,depth) {return false}
        let s=&self.r.sources[at.file];
        let n=s.node(at.node);
        let child=|node| Ref {node,..at};
        match n.kind.as_str() {
            "Binary" if s.thor && n.op=="++" => ["left","right"].iter().all(|key|
                s.role(at.node,key).is_some_and(|id|self.concat(child(id),words,depth+1))),
            "Paren" => s.role(at.node,"expr").is_some_and(|id|self.concat(child(id),words,depth+1)),
            "Ident" => constant(self.r,at).is_some_and(|v|self.concat(v,words,depth+1)),
            "Compound" => {
                let ty=s.role(at.node,"type");
                if words {
                    ty.is_some_and(|v|s.node(v).kind=="ArrayType" && s.node(v).op.is_empty()
                        && s.role(v,"len").is_none()
                        && s.role(v,"elem").is_some_and(|e|self.r.native_builtin(child(e),"string")))
                        && s.group(at.node,"elems").iter().all(|&id|self.constant_text(child(id),depth+1))
                } else {
                    ty.map_or_else(||s.thor && s.text(at.node).starts_with('['),
                        |v|s.node(v).kind=="ArrayType" && s.role(v,"len").is_some() && self.plain(child(v),depth+1))
                        && s.group(at.node,"elems").iter().all(|&id|self.table_element(child(id),depth+1))
                }
            }
            _=>false,
        }
    }

    // A compile-time string has static backing. This is purely a lifetime
    // fact: do not concatenate bytes, infer NUL termination or assume a
    // particular configuration. Calls and runtime string owners stay out.
    pub(super) fn constant_text(&mut self, at: Ref, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        if matches!(self.folded.get(&at), Some(Scalar::Text)) {
            return true;
        }
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |node| Ref { node, ..at };
        match n.kind.as_str() {
            "Literal" => n.op == "string",
            "Ident" => self.selected_slot(at,depth+1).or_else(||constant(self.r, at))
                .is_some_and(|v| self.constant_text(v, depth + 1)),
            "Paren" => s
                .role(at.node, "expr")
                .is_some_and(|v| self.constant_text(child(v), depth + 1)),
            "Call" if s.role(at.node,"callee").is_some_and(|v|self.r.native_builtin(child(v),"string")) =>
                matches!(s.group(at.node,"args"),[load] if s.node(*load).kind=="Call"
                    && s.role(*load,"callee").is_some_and(|c|s.node(c).kind=="Directive" && s.text(c)=="#load")
                    && matches!(s.group(*load,"args"),[path] if s.node(*path).kind=="Literal" && s.node(*path).op=="string")),
            "Call" => {
                s.role(at.node, "callee")
                    .is_some_and(|v| s.node(v).kind == "Directive" && s.text(v) == "#config")
                    && matches!(s.group(at.node, "args"), [key, default] if s.node(*key).kind == "Ident"
                    && self.constant_text(child(*default), depth + 1))
            }
            "Binary" => {
                let (Some(l), Some(r)) = (s.role(at.node, "left"), s.role(at.node, "right")) else {
                    return false;
                };
                let (l, r) = (child(l), child(r));
                match n.op.as_str() {
                    "+" => self.constant_text(l, depth + 1) && self.constant_text(r, depth + 1),
                    "*" if s.thor => {
                        self.constant_text(l, depth + 1) && self.literal(r, depth + 1)
                            || self.literal(l, depth + 1) && self.constant_text(r, depth + 1)
                    }
                    _ => false,
                }
            }
            "CompileSwitchExpr" => {
                let Some(cases) = n.data["cases"].as_array() else {
                    return false;
                };
                // Only use a text result when every arm has static storage.
                !cases.is_empty()
                    && cases.iter().all(|case| {
                        Span::from_wire(&case["result"])
                            .and_then(|span| s.at(span, at.node))
                            .is_some_and(|v| self.constant_text(child(v), depth + 1))
                    })
            }
            _ => false,
        }
    }

    // An explicit #run of reviewed numeric math has only a scalar result, even
    // when the vet resolver does not retain the compiler's materialized value.
    fn numeric_initializer(&mut self, at: Ref, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let child = |node| Ref { node, ..at };
        if s.node(at.node).kind != "Call" {
            return self.literal(at, depth + 1);
        }
        let Some(callee) = s.role(at.node, "callee") else {
            return false;
        };
        let args = s.group(at.node, "args");
        (number(self.r, child(callee)) && args.len() == 1
            || self.math_arity(child(callee), depth + 1) == Some(args.len()))
            && args.iter().all(|n| self.numeric_initializer(child(*n), depth + 1))
    }
    pub(super) fn table(&mut self, at: Ref, depth: usize) -> bool {
        if let Some(ok) = self.tables.get(&at) {
            return *ok;
        }
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind == "Ident" {
            // The symbol and initializer are fixed for this resolved syntax
            // node. Mutable values never acquire a table proof on a later path.
            let ok = self.r.symbol(at).is_some_and(|i| {
                let sym = &self.r.symbols[i];
                (sym.constant || sym.immutable) && !sym.parameter && !sym.result
                    && sym.value.is_some_and(|node| self.table(Ref { node, ..sym.reference }, depth + 1))
            });
            if self.exhausted.is_none() { self.tables.insert(at, ok); }
            return ok;
        }
        let ok = s.node(at.node).kind == "Compound"
            && s.role(at.node, "type").is_some_and(|t| {
                s.node(t).kind == "ArrayType"
                    && s.node(t).op.is_empty()
                    && s.role(t, "len").is_none()
                    && s.role(t, "elem")
                        .is_some_and(|v| self.plain(Ref { node: v, ..at }, depth + 1))
            })
            && s.group(at.node, "elems")
                .iter()
                .all(|v| self.table_element(Ref { node: *v, ..at }, depth + 1));
        self.tables.insert(at, ok);
        ok
    }
    fn table_element(&mut self, at: Ref, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind == "Compound" && s.role(at.node, "type").is_none() {
            s.group(at.node, "elems")
                .iter()
                .all(|v| self.table_element(Ref { node: *v, ..at }, depth + 1))
        } else {
            self.literal(at, depth + 1)
        }
    }

    // Each element points at process-lifetime literal data. This is a
    // read-only table contract, not a general contract for string fields.
    pub(super) fn text_table(&mut self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Compound" {
            return false;
        }
        let Some(typ) = s.role(at.node, "type") else {
            return false;
        };
        let child = |node| Ref { node, ..at };
        s.node(typ).kind == "ArrayType"
            && s.node(typ).op.is_empty()
            && s.role(typ, "len")
                .is_some_and(|n| self.literal(child(n), 1) || self.plain(child(n), 1))
            && s.role(typ, "elem")
                .is_some_and(|n| self.r.native_builtin(child(n), "string"))
            && s.group(at.node, "elems").iter().all(|n| {
                if !self.step(Ref { node: *n, ..at }, 1) {
                    return false;
                }
                let elem = if s.node(*n).kind == "FieldValue" {
                    if !s
                        .role(*n, "field")
                        .is_some_and(|k| s.node(k).kind == "ImplicitSelector")
                    {
                        return false;
                    }
                    s.role(*n, "value")
                } else {
                    Some(*n)
                };
                elem.is_some_and(|v| s.node(v).kind == "Literal" && s.node(v).op == "string")
            })
    }

    // The RNG contract is for the closed executable's default generator.
    // The structural proof admits no assignments to context or startup hooks.
    pub(super) fn clock_or_rand(&mut self, mut at: Ref, mut depth: usize) -> Option<ClockOrRand> {
        while self.step(at, depth) && direct_name(self.r, at) {
            let s = &self.r.sources[at.file];
            match s.text(at.node).rsplit('.').next()? {
                "now" | "since" | "duration_milliseconds" => {
                    if let Some(name) = self.r.library_member(at, "core:time") {
                        return match name.as_str() {
                            "now" => Some(ClockOrRand::Now),
                            "since" => Some(ClockOrRand::Since),
                            "duration_milliseconds" => Some(ClockOrRand::Milliseconds),
                            _ => None,
                        };
                    }
                }
                "int_range" if self.r.library_member(at, "core:math/rand").as_deref() == Some("int_range") => {
                    return Some(ClockOrRand::IntRange)
                }
                name @ ("int31" | "float32" | "int_max") if self.r.library_member(at,"core:math/rand").as_deref()==Some(name) => {
                    return Some(if name=="int_max" {ClockOrRand::IntMax} else {ClockOrRand::RandomScalar})
                }
                "int63_max" if self.r.library_member(at, "core:math/rand").as_deref() == Some("int63_max") => {
                    return Some(ClockOrRand::Int63Max)
                }
                _ => {}
            }
            at = constant(self.r, at)?;
            depth += 1;
        }
        None
    }

    pub(super) fn math_arity(&mut self, mut at: Ref, mut depth: usize) -> Option<usize> {
        while self.step(at, depth) && direct_name(self.r, at) {
            if let Some(name) = self.r.library_member(at, "core:math") {
                return match name.as_str() {
                    "to_radians" | "round" | "sqrt" | "sqrt_f64" | "floor_f64" | "ceil_f64" | "sin" | "cos" | "tan" | "acos" => {
                        Some(1)
                    }
                    "hypot" | "pow_f64" => Some(2),
                    _ => None,
                };
            }
            at = constant(self.r, at)?;
            depth += 1;
        }
        None
    }

    // A constant may name another procedure without running its body. A call
    // still needs a summary of the resolved unconditional procedure.
    pub(super) fn procedure(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        if !direct_name(self.r, at) {
            return None;
        }
        let id = self.r.symbol(at)?;
        let sym = &self.r.symbols[id];
        if !sym.constant || sym.immutable || sym.parameter || sym.result {
            return None;
        }
        if let Some(cached) = self.procedures.get(&id) {
            return *cached;
        }
        if !self.step(at, depth) {
            return None;
        }
        let value = Ref { node: sym.value?, ..sym.reference };
        let result = if self.r.sources[value.file].node(value.node).kind == "Procedure" {
            Some(sym.reference)
        } else {
            self.procedure(value, depth + 1)
        };
        if self.exhausted.is_none() {
            self.procedures.insert(id, result);
        }
        result
    }

    // Resolve slice type syntax only. This does not classify a slice value as plain.
    pub(super) fn slice_type(&mut self, mut at: Ref, mut depth: usize) -> Option<Ref> {
        loop {
            let s = &self.r.sources[at.file];
            if s.node(at.node).kind == "ArrayType" {
                return (s.role(at.node, "len").is_none() && s.node(at.node).op.is_empty())
                    .then_some(at);
            }
            at = constant(self.r, at)?;
            depth += 1;
            if !self.step(at, depth) {
                return None;
            }
        }
    }
    // A fixed array *type* can contain slice headers without initializing any
    // storage. Never use this for an array value or to classify it as plain.
    fn slice_array_type(&mut self, mut at: Ref) -> bool {
        let mut depth = 0;
        let mut fixed = false;
        loop {
            let s = &self.r.sources[at.file];
            let n = s.node(at.node);
            if n.kind == "ArrayType" && n.op.is_empty() {
                let Some(len) = s.role(at.node, "len") else {
                    return fixed && slice_rows(self.r, at).is_some();
                };
                let Some(elem) = s.role(at.node, "elem") else { return false };
                if !matches!(self.untyped_integer(Ref { node: len, ..at }, depth + 1), Some(0..)) {
                    return false;
                }
                fixed = true;
                at.node = elem;
            } else if let Some(next) = constant(self.r, at) {
                at = next;
            } else {
                return false;
            }
            depth += 1;
            if !self.step(at, depth) { return false; }
        }
    }

    fn callback_constant(&mut self, value: Ref) -> bool {
        let s=&self.r.sources[value.file];
        let literal=s.node(value.node).kind=="Compound";
        let ty=if literal {
            let Some(node)=s.role(value.node,"type") else {return false};
            Ref{node,..value}
        } else {value};
        let Some((_,array))=callback_shape(self.r,ty,0,|a,d|self.step(a,d).then_some(()).ok_or(())).ok().flatten() else {return false};
        if !literal {return true;}
        let Some(len)=array.and_then(|a|self.r.sources[a.file].role(a.node,"len").map(|node|Ref{node,..a})) else {return false};
        if self.r.sources[len.file].text(len.node)!="?" && self.untyped_integer(len,0).is_none() {return false;}
        s.group(value.node,"elems").iter().all(|&node|{
            let entry=Ref{node,..value};
            self.step(entry,0) && (self.r.native_builtin(entry,"nil") || self.procedure(entry,0).is_some())
        })
    }

    // Use the same selection as the compiler. Inactive results need not
    // even resolve in the selected configuration. Each name keeps its own slot.
    fn constant_tuple(&mut self,decl:Ref,depth:usize)->Option<&'s [NodeId]> {
        let s=&self.r.sources[decl.file];
        let [node]=s.group(decl.node,"values") else{return None};
        if s.node(*node).kind!="CompileSwitchExpr" || s.node(decl.node).mutable
            || s.node(decl.node).immutable || !self.step(decl,depth){return None;}
        let at=Ref{node:*node,..decl};
        let selected=self.r.compile_switch_selected(at,&Default::default())?;
        let arm=s.node(*node).data["cases"].as_array()?.iter().find(|case|
            case["start"].as_u64()==Some(selected.start as u64) && case["end"].as_u64()==Some(selected.end as u64))?;
        let result=s.at(Span::from_wire(&arm["result"])?,*node)?;
        let slots=s.group(result,"args");
        (s.node(result).kind=="SwitchResults" && slots.len()==s.group(decl.node,"names").len()).then_some(slots)
    }

    fn selected_slot(&mut self,at:Ref,depth:usize)->Option<Ref>{
        let sym=&self.r.symbols[self.r.symbol(at)?];
        let decl=sym.reference;
        let s=&self.r.sources[decl.file];
        if !sym.constant || s.group(decl.node,"names").len()<2 {return None;}
        let slots=self.constant_tuple(decl,depth)?;
        let index=s.group(decl.node,"names").iter().position(|n| *n==sym.name_node)?;
        Some(Ref{node:slots[index],..decl})
    }

    // A literal table of records may include immutable string data. This
    // certifies initialization only. It does not make string fields plain
    // or grant the table any write, transfer or deletion capability.
    fn static_rows(&mut self, at: Ref) -> Option<()> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Compound" { return None; }
        let a = s.role(at.node, "type")?;
        if s.node(a).kind != "ArrayType" || !s.node(a).op.is_empty() || s.role(a,"len").is_some() {return None;}
        let elem = Ref {node: s.role(a,"elem")?, ..at};
        let record = record_type(self.r, elem, 1, |t,d| self.step(t,d).then_some(()).ok_or(())).ok()??;
        let t = &self.r.sources[record.file];
        if t.role(record.node,"params").is_some() {return None;}
        let mut text = Vec::new();
        for &field in &t.node(t.role(record.node,"fields")?).children {
            let ty = Ref {node:t.role(field,"type")?, ..record};
            let string = self.r.native_builtin(ty,"string");
            if t.node(field).kind != "Field" || !t.group(field,"attributes").is_empty() ||
                t.role(field,"default").is_some() || t.node(field).data["using_field"]==true ||
                !string && !self.plain(ty,2) {return None;}
            for &name in t.group(field,"names") {
                if !self.step(Ref{node:name,..record},2) {return None;}
                text.push(string);
            }
        }
        if !text.contains(&true) {return None;}
        for &row in s.group(at.node,"elems") {
            if !self.step(Ref{node:row,..at},2) || s.node(row).kind!="Compound" || s.role(row,"type").is_some(){return None;}
            let values=s.group(row,"elems");
            if values.len()!=text.len(){return None;}
            for (&v,&string) in values.iter().zip(&text) {
                if !self.step(Ref{node:v,..at},3) || !(if string {
                    s.node(v).kind=="Literal" && s.node(v).op=="string"
                } else {
                    s.node(v).kind=="ImplicitSelector" || s.node(v).kind=="Literal" && matches!(s.node(v).op.as_str(),"integer"|"float"|"rune")
                }) {return None;}
            }
        }
        Some(())
    }

    pub(super) fn declaration(&mut self, at: Ref) -> Result<(), NodeId> {
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let values = s.group(at.node, "values");
        let ann = s.role(at.node, "type");
        if !s.group(at.node, "attributes").is_empty() || !crate::scoped::names(s, at.node).is_empty() {
            return Err(at.node);
        }
        if let Some(t) = ann {
            if !self.plain(Ref { node: t, ..at }, 0) {
                return Err(t);
            }
        }
        if values.is_empty() {
            return ann.map(|_| ()).ok_or(at.node);
        }
        if let Some(slots)=self.constant_tuple(at,0) {
            return slots.iter().try_for_each(|&node| {
                let v=Ref{node,..at};
                (self.literal(v,1) || self.constant_text(v,1)).then_some(()).ok_or(node)
            });
        }
        values.iter().try_for_each(|v| {
            let value = Ref { node: *v, ..at };
            let allowed = self.literal(value, 0)
                || ((!n.mutable || n.immutable) && (self.text_table(value) || self.table(value, 0)))
                || (!n.mutable
                    && !n.immutable
                    && (ann.is_none() && self.static_rows(value).is_some()
                        || self.constant_text(value, 0) || self.plain(value, 0) || self.callback_constant(value)
                        || matches!(s.node(*v).kind.as_str(), "Ident" | "Selector")
                            && (self.procedure(value, 0).is_some()
                                || self.r.native_builtin_alias(value, "expand_values")
                                || self.r.library_member(value, "core:math").is_some()
                                || self.r.library_member(value, "core:time").is_some())
                        || self.slice_type(value,0).is_some_and(|t| {
                            self.r.sources[t.file].role(t.node,"elem")
                                .is_some_and(|node| self.plain(Ref{node,..t},1))
                        })
                        || ann.is_none() && self.slice_array_type(value)));
            if allowed {
                Ok(())
            } else {
                Err(*v)
            }
        })
    }
}
