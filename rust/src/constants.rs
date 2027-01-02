//! Compile-time arguments carry values, rather than just their scalar types.
use super::*;
impl Resolver<'_> {
    pub(crate) fn build_define(&self, name: &str) -> Option<&str> {
        let prefix = format!("-define:{}=", name.trim_matches('"'));
        self.flags
            .iter()
            .rev()
            .find_map(|flag| flag.strip_prefix(&prefix))
    }

    pub fn untyped_operand(&mut self, r: Ref) -> bool {
        self.untyped_operand_at(r, &mut HashSet::new())
    }
    fn untyped_operand_at(&mut self, r: Ref, seen: &mut HashSet<Ref>) -> bool {
        if !seen.insert(r) {
            return false;
        }
        let source = &self.sources[r.file];
        let node = source.node(r.node);
        let child = |role: &str| {
            source
                .role(r.node, role)
                .map(|node| Ref { file: r.file, node })
        };
        if node.kind == "Paren" {
            return child("expr").is_none_or(|child| self.untyped_operand_at(child, seen));
        }
        if node.kind == "ImplicitSelector" || source.text(r.node) == "nil" {
            return true;
        }
        if let Some(symbol) = self.symbol(r).map(|index| self.symbols[index].clone()) {
            if self.sources[symbol.reference.file]
                .node(symbol.reference.node)
                .kind
                == "Declaration"
            {
                if symbol.annotation.is_some() || !symbol.constant {
                    return false;
                }
                return symbol.value.is_none_or(|node| {
                    self.untyped_operand_at(
                        Ref {
                            file: symbol.reference.file,
                            node,
                        },
                        seen,
                    )
                });
            }
        }
        if node.kind == "Binary" {
            if matches!(node.op.as_str(), "==" | "!=" | "<" | ">" | "<=" | ">=") {
                return true;
            }
            if !matches!(node.op.as_str(), "in" | "not_in") {
                let roles = if matches!(node.op.as_str(), "<<" | ">>") {
                    ["left"].as_slice()
                } else {
                    ["left", "right"].as_slice()
                };
                return roles.iter().all(|role| {
                    child(role)
                        .is_none_or(|child| self.untyped_operand_at(child, &mut seen.clone()))
                });
            }
        }
        if node.kind == "Unary" && matches!(node.op.as_str(), "+" | "-" | "~" | "!") {
            return child("expr").is_none_or(|child| self.untyped_operand_at(child, seen));
        }
        if matches!(node.kind.as_str(), "Ternary" | "WhenExpr") {
            return ["x", "y"].iter().all(|role| {
                child(role).is_none_or(|child| self.untyped_operand_at(child, &mut seen.clone()))
            });
        }
        if node.kind == "Call" {
            let builtin = crate::purity::builtin_call(self, r);
            let args = source.group(r.node, "args");
            match builtin.as_deref() {
                Some("size_of" | "align_of" | "offset_of") => return true,
                Some(
                    "min" | "max" | "abs" | "clamp" | "complex" | "quaternion" | "real" | "imag"
                    | "jmag" | "kmag" | "conj",
                ) => {
                    return args.iter().all(|node| {
                        self.untyped_operand_at(
                            Ref {
                                file: r.file,
                                node: *node,
                            },
                            &mut seen.clone(),
                        )
                    })
                }
                Some("len" | "cap") if !args.is_empty() => {
                    let arg = Ref {
                        file: r.file,
                        node: args[0],
                    };
                    let typ = self.type_of(arg);
                    let mut base = &typ;
                    while let Type::Nominal(_, inner) = base {
                        base = inner;
                    }
                    if matches!(base, Type::Array { .. }) {
                        return true;
                    }
                    if typ.is_string() {
                        return !self.runtime_operand(arg);
                    }
                }
                _ => {}
            }
        }
        self.type_of(r).untyped()
    }
}
impl Type {
    /// Floating/complex constant coercion is authoritative in Odin. In
    /// particular, an integer source packet is not its rounded formal value.
    pub(crate) fn native_float_constant(&self) -> bool {
        match self {
            Self::Nominal(_, inner) => inner.native_float_constant(),
            Self::Scalar { name, .. } => {
                name.starts_with("complex")
                    || name.starts_with("quaternion")
                    || name.starts_with('f')
                        && name.chars().nth(1).is_some_and(|ch| ch.is_ascii_digit())
            }
            _ => false,
        }
    }
    pub fn resolved(&self) -> bool {
        match self {
            Self::Unknown | Self::Generic => false,
            Self::Matrix{elem,rows,columns,..}=>rows.is_some()&&columns.is_some()&&elem.resolved(),
            Self::Record(_, args) => args.iter().all(|(_, typ)| typ.resolved()),
            Self::Anonymous(fields) => fields.iter().all(|(_, typ)| typ.resolved()),
            Self::Array { elem, length } | Self::Vector { elem, length } | Self::Fixed { elem, length } => {
                length.is_some() && elem.resolved()
            }
            Self::Nominal(_, elem)
            | Self::Slice(elem)
            | Self::Dynamic(elem)
            | Self::Pointer(elem)
            | Self::SoaStorage(elem)
            | Self::Soa(elem)
            | Self::Set(elem) => elem.resolved(),
            Self::Map { key, value } => key.resolved() && value.resolved(),
            _ => true,
        }
    }
}
impl Resolver<'_> {
    pub fn context_integer(&self, r: Ref, bindings: &Substitutions) -> Option<i128> {
        match self.constant_value(r, bindings, None)? {
            Constant::Integer(value) => Some(value),
            _ => None,
        }
    }
    pub fn constant_value(
        &self,
        r: Ref,
        bindings: &Substitutions,
        expected: Option<&Type>,
    ) -> Option<Constant> {
        if expected.is_some_and(Type::native_float_constant) {
            return None;
        }
        self.constant_value_seen(r, bindings, expected, &mut HashSet::new())
    }
    fn constant_value_seen(
        &self,
        r: Ref,
        bindings: &Substitutions,
        expected: Option<&Type>,
        seen: &mut HashSet<Ref>,
    ) -> Option<Constant> {
        if let Some(value) = self.evaluated.get(&r) {
            match value["kind"].as_str()? {
                "integer" => return value["value"].as_str()?.parse().ok().map(Constant::Integer),
                "bool" => return value["value"].as_bool().map(Constant::Boolean),
                _ => {}
            }
        }
        if !seen.insert(r) || seen.len() > 64 {
            return None;
        }
        let s = &self.sources[r.file];
        let n = s.node(r.node);
        let role = |name| s.role(r.node, name).map(|node| Ref { file: r.file, node });
        if matches!(n.kind.as_str(), "Ident" | "PolyType" | "Selector") {
            if self.symbol(r).is_some_and(|index| {
                let symbol = &self.symbols[index];
                self.bound_constants
                    .get(&(symbol.reference, symbol.name.clone()))
                    .is_some_and(|(typ, _)| typ.native_float_constant())
            }) {
                return None;
            }
            if let Some(Type::Constant(value)) = self.bound_type(r, bindings) {
                return Some(value.clone());
            }
            if let Some(index) = self.symbol(r) {
                let symbol = &self.symbols[index];
                if let Some((typ, value)) = self
                    .bound_constants
                    .get(&(symbol.reference, symbol.name.clone()))
                {
                    match value["kind"].as_str()? {
                        "integer" => {
                            let value = value["value"].as_str()?.parse().ok()?;
                            let mut typ = typ;
                            while let Type::Nominal(_, inner) = typ {
                                typ = inner;
                            }
                            return Some(if let Type::Enum(owner) = typ {
                                Constant::Enum(*owner, value)
                            } else {
                                Constant::Integer(value)
                            });
                        }
                        "bool" => return value["value"].as_bool().map(Constant::Boolean),
                        "string" => {
                            let text = value["bytes"].as_str()?;
                            let bytes = text
                                .as_bytes()
                                .chunks_exact(2)
                                .map(|pair| {
                                    u8::from_str_radix(std::str::from_utf8(pair).ok()?, 16).ok()
                                })
                                .collect::<Option<Vec<_>>>()?;
                            return String::from_utf8(bytes).ok().map(Constant::Text);
                        }
                        _ => {}
                    }
                }
                if symbol.constant {
                    if let Some(value) = symbol.value {
                        return self.constant_value_seen(
                            Ref {
                                file: symbol.reference.file,
                                node: value,
                            },
                            bindings,
                            expected,
                            seen,
                        );
                    }
                }
            }
        }
        if let Some(value) = self.constant_int(r) {
            return Some(Constant::Integer(value));
        }
        match n.kind.as_str() {
            "Call"
                if role("callee").is_some_and(|callee| {
                    s.node(callee.node).kind == "Directive" && s.text(callee.node) == "#config"
                }) =>
            {
                let args = s.group(r.node, "args");
                if args.len() != 2 {
                    return None;
                }
                let default = self.constant_value_seen(
                    Ref { file: r.file, node: args[1] }, bindings, expected, seen,
                )?;
                let Some(value) = self.build_define(s.text(args[0])) else {
                    return Some(default);
                };
                // Since dev-2026-12a, #config interprets the raw flag in
                // the default's type. Quotes in a string flag are data.
                match default {
                    Constant::Text(_) => Some(Constant::Text(value.into())),
                    Constant::Boolean(_) => value.parse().ok().map(Constant::Boolean),
                    Constant::Enum(owner, _) => self.enum_ordinal(owner, value, bindings)
                        .map(|v| Constant::Enum(owner, v)),
                    Constant::Integer(_) => {
                        let raw = value.strip_prefix(['-', '+']).unwrap_or(value);
                        let text = raw.replace('_', "");
                        let (radix, digits) = integer_digits(&text);
                        if !digits.starts_with(|c: char| c.is_digit(radix)) { return None; }
                        let number = if value.starts_with('-') {
                            i128::from_str_radix(&format!("-{digits}"), radix)
                        } else {
                            i128::from_str_radix(digits, radix)
                        };
                        number.ok().map(Constant::Integer)
                    }
                }
            }
            "Call"
                if role("callee").is_some_and(|callee| self.native_builtin(callee, "size_of")) =>
            {
                let args = s.group(r.node, "args");
                if args.len() != 1 {
                    return None;
                }
                let arg = Ref {
                    file: r.file,
                    node: args[0],
                };
                let typ = bindings
                    .get(s.text(args[0]))
                    .cloned()
                    .or_else(|| self.primitive(arg));
                typ.as_ref().and_then(|typ|self.simple_size(typ))
                    .or_else(||self.homogeneous_record_size(arg))
                    .map(Constant::Integer)
            }
            "Ident" if s.text(r.node) == "true" => Some(Constant::Boolean(true)),
            "Ident" if s.text(r.node) == "false" => Some(Constant::Boolean(false)),
            "Ident" if matches!(s.text(r.node), "ODIN_DEBUG" | "ODIN_VALGRIND_SUPPORT" | "ODIN_NO_CRT") => {
                self.native_boolean(r).map(Constant::Boolean)
            }
            "Literal" if s.text(r.node).starts_with(['"', '`']) => crate::lower::unquote(s.text(r.node))
                .ok()
                .map(Constant::Text),
            "Paren" => self.constant_value_seen(role("expr")?, bindings, expected, seen),
            "Unary" => {
                let value = self.constant_value_seen(role("expr")?, bindings, expected, seen)?;
                match (n.op.as_str(), value) {
                    ("-", Constant::Integer(v)) => v.checked_neg().map(Constant::Integer),
                    ("+", Constant::Integer(v)) => Some(Constant::Integer(v)),
                    ("!", Constant::Boolean(v)) => Some(Constant::Boolean(!v)),
                    _ => None,
                }
            }
            "Binary" => {
                let left_site = role("left")?;
                let right_site = role("right")?;
                let mut left =
                    self.constant_value_seen(left_site, bindings, expected, &mut seen.clone());
                let context = match &left {
                    Some(Constant::Enum(owner, _)) => Some(Type::Enum(*owner)),
                    _ => None,
                };
                let right = self.constant_value_seen(
                    right_site,
                    bindings,
                    context.as_ref().or(expected),
                    &mut seen.clone(),
                )?;
                if left.is_none() {
                    if let Constant::Enum(owner, _) = &right {
                        left = self.constant_value_seen(
                            left_site,
                            bindings,
                            Some(&Type::Enum(*owner)),
                            &mut seen.clone(),
                        );
                    }
                }
                let left = left?;
                match (left, right) {
                    (Constant::Integer(a), Constant::Integer(b)) => {
                        let result = match n.op.as_str() {
                            "+" => a.checked_add(b),
                            "-" => a.checked_sub(b),
                            "*" => a.checked_mul(b),
                            "/" => a.checked_div(b),
                            "%" => a.checked_rem(b),
                            "&" => Some(a & b),
                            "|" => Some(a | b),
                            "~" => Some(a ^ b),
                            "&~" => Some(a & !b),
                            "<<" => u32::try_from(b).ok().and_then(|shift| {
                                a.checked_shl(shift)
                                    .filter(|value| value.checked_shr(shift) == Some(a))
                            }),
                            ">>" => u32::try_from(b).ok().and_then(|shift| a.checked_shr(shift)),
                            _ => None,
                        };
                        if let Some(value) = result {
                            return Some(Constant::Integer(value));
                        }
                        let value = match n.op.as_str() {
                            "==" => a == b,
                            "!=" => a != b,
                            "<" => a < b,
                            "<=" => a <= b,
                            ">" => a > b,
                            ">=" => a >= b,
                            _ => return None,
                        };
                        Some(Constant::Boolean(value))
                    }
                    (Constant::Boolean(a), Constant::Boolean(b)) => {
                        Some(Constant::Boolean(match n.op.as_str() {
                            "&&" => a && b,
                            "||" => a || b,
                            "==" => a == b,
                            "!=" => a != b,
                            _ => return None,
                        }))
                    }
                    (a, b) if n.op == "==" || n.op == "!=" => {
                        Some(Constant::Boolean((a == b) == (n.op == "==")))
                    }
                    _ => None,
                }
            }
            "ImplicitSelector" | "Selector" => {
                let owner = match expected {
                    Some(Type::Enum(owner)) => *owner,
                    _ => return None,
                };
                if n.kind == "Selector" && !self.denotes_type(role("expr")?) {
                    return None;
                }
                let field = role("field")
                    .map(|r| self.sources[r.file].text(r.node))
                    .unwrap_or(s.text(r.node).trim_start_matches('.'));
                self.enum_ordinal(owner, field, bindings)
                    .map(|value| Constant::Enum(owner, value))
            }
            _ => None,
        }
    }
    // In an ordinary struct of identical primitive fields, each field's
    // size is a multiple of its alignment, including the last one. Mixed
    // layouts, explicit directives and polymorphic records remain native.
    fn homogeneous_record_size(&self, arg: Ref) -> Option<i128> {
        let symbol = &self.symbols[self.symbol(arg)?];
        if !symbol.constant || symbol.parameter {return None;}
        let source = &self.sources[symbol.reference.file];
        let owner = symbol.value?;
        if source.node(owner).kind != "StructType" || source.text(owner).split_once('{')?.0.trim() != "struct" {return None;}
        let fields = source.role(owner, "fields").map(|list|source.node(list).children.as_slice())
            .unwrap_or_else(||source.group(owner,"fields"));
        let mut element = None;
        let mut count = 0i128;
        for &field in fields {
            if source.node(field).kind != "Field" || source.text(field).contains('#') {return None;}
            let typ = self.primitive(Ref{file:symbol.reference.file,node:source.role(field,"type")?})?;
            if !matches!(&typ,Type::Scalar{..}) || element.as_ref().is_some_and(|old|old!=&typ) {return None;}
            element = Some(typ);
            let names = source.group(field,"names");
            if names.is_empty() {return None;}
            count = count.checked_add(names.len() as i128)?;
        }
        self.simple_size(&element?)?.checked_mul(count)
    }

    pub(crate) fn simple_size(&self, typ: &Type) -> Option<i128> {
        let pointer = match self
            .flags
            .iter()
            .find_map(|flag| flag.strip_prefix("-target:"))
            .and_then(|target| target.split_once('_'))
        {
            Some((_, "i386" | "arm32" | "wasm32")) => 4,
            Some((_, "amd64" | "arm64" | "riscv64" | "wasm64" | "spirv64")) => 8,
            None => std::mem::size_of::<usize>() as i128,
            _ => return None,
        };
        match typ {
            Type::Nominal(_, base) => self.simple_size(base),
            Type::Pointer(_) | Type::Procedure(_) | Type::Function(_, _) => Some(pointer),
            Type::Slice(_) => Some(2 * pointer),
            Type::String { name, .. } => Some(if name.starts_with("cstring") {
                pointer
            } else {
                2 * pointer
            }),
            Type::Scalar { name, .. } => match name.as_str() {
                "bool" | "byte" => Some(1),
                "rune" => Some(4),
                "int" | "uint" | "uintptr" | "rawptr" | "typeid" => Some(pointer),
                "any" => Some(2 * pointer),
                _ => name
                    .trim_start_matches(['i', 'u', 'f', 'b'])
                    .trim_end_matches("le")
                    .trim_end_matches("be")
                    .parse::<i128>()
                    .ok()
                    .filter(|bits| [8, 16, 32, 64, 128].contains(bits))
                    .map(|bits| bits / 8),
            },
            Type::Matrix{elem,rows:Some(rows),columns:Some(columns),..}=>self.simple_size(elem)?.checked_mul(*rows)?.checked_mul(*columns),
            Type::Array {
                elem,
                length: Some(length),
            } | Type::Vector{elem,length:Some(length)} => self.simple_size(elem)?.checked_mul(*length),
            _ => None,
        }
    }
    pub(crate) fn enum_ordinal(&self, owner: Ref, field: &str, context: &Substitutions) -> Option<i128> {
        let source = &self.sources[owner.file];
        let mut bindings = context.clone();
        let mut next = Some(0i128);
        for member in source.group(owner.node, "members") {
            let named = source.role(*member, "field").unwrap_or(*member);
            let name = source.text(named);
            let value = if let Some(value) = source.role(*member, "value") {
                self.context_integer(
                    Ref {
                        file: owner.file,
                        node: value,
                    },
                    &bindings,
                )
            } else {
                next
            };
            if name == field {
                return value;
            }
            if let Some(value) = value {
                bindings.insert(
                    Self::enum_binding_key(owner, name),
                    Type::Constant(Constant::Integer(value)),
                );
            }
            next = value.and_then(|value| value.checked_add(1));
        }
        None
    }
    pub fn constant_parameter_bindings(
        &mut self,
        sig: Ref,
        args: &[Ref],
        context: &Substitutions,
    ) -> Substitutions {
        let mut bindings = Substitutions::new();
        let layout = self.signature_layout(sig);
        for parameter in &layout.constants {
            let Some(arg) = args.get(parameter.index) else { continue; };
            let arg_source = &self.sources[arg.file];
            let value = arg_source
                .role(arg.node, "value")
                .map(|node| Ref {
                    file: arg.file,
                    node,
                })
                .unwrap_or(*arg);
            let expected = parameter.annotation.map(|annotation| self.specialized_type(annotation, context));
            bindings.insert(
                parameter.name.clone(),
                self.constant_value(value, context, expected.as_ref())
                    .map(Type::Constant)
                    .unwrap_or(Type::Unknown),
            );
        }
        bindings
    }
}
