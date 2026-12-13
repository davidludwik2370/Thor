//! A zero-initialized fixed label buffer keeps its last byte zero throughout
//! its scope. It has a dedicated local kind so no slice, mutable pointer, I/O
//! writer or unchecked index assignment can invalidate that invariant.
use super::*;

// The original title-candidate scan had one WORK_LIMIT allowance. Share it
// across all candidate discovery, including helper bodies. A missed hint only
// leaves the ordinary buffer rules in force.
pub(super) struct Candidates {
    remaining: usize,
    procedures: HashSet<Ref>,
    labels: HashSet<Ref>,
    titles: HashSet<Ref>,
}

impl Default for Candidates {
    fn default() -> Self {
        Self {
            remaining: values::WORK_LIMIT,
            procedures: HashSet::new(),
            labels: HashSet::new(),
            titles: HashSet::new(),
        }
    }
}

impl Candidates {
    fn visit(&mut self, r: &Resolver<'_>, proc: Ref) {
        if self.remaining == 0 || !self.procedures.insert(proc) {
            return;
        }
        let s = &r.sources[proc.file];
        let text = s.text(proc.node);
        if !text.contains("cstring") {
            return;
        }
        for node in s.descendants(proc.node).take(self.remaining) {
            self.remaining -= 1;
            let at = Ref { node, ..proc };
            let Some(base) = raylib::buffer_address(r, at) else {
                continue;
            };
            let Some(id) = r.symbol(Ref { node: base, ..at }) else {
                continue;
            };
            let decl = r.symbols[id].reference;
            self.labels.insert(decl);
            // A title may be selected by a conditional expression. Keep its
            // stricter retained-storage rules independent of ephemeral labels.
            let enclosing = s.ancestors(node).find(|n| s.node(*n).kind != "Ternary");
            if enclosing.and_then(|n| s.role(n, "callee")).is_some_and(|c| {
                s.text(c).rsplit('.').next() == Some("SetWindowTitle")
                    || r.library_member(Ref { node: c, ..proc }, "vendor:raylib").as_deref() == Some("SetWindowTitle")
            }) {
                self.titles.insert(decl);
            }
        }
    }
}

impl Check<'_, '_> {
    fn buffer_capacity(&mut self, decl: Ref, depth: usize) -> Option<usize> {
        let s = &self.r.sources[decl.file];
        let ty = s.role(decl.node, "type")?;
        let len = Ref {
            node: s.role(ty, "len")?,
            ..decl
        };
        usize::try_from(self.shapes.untyped_integer(len, depth)?).ok()
    }

    pub(super) fn window_buffer_kind(&mut self, decl: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[decl.file];
        let capacity = self.buffer_capacity(decl, depth + 1)?;
        if capacity == 0 {
            return None;
        }
        let proc = Ref {
            node: s.ancestors(decl.node).find(|n| s.node(*n).kind == "Procedure")?,
            ..decl
        };
        self.buffer_candidates.visit(self.r, proc);
        if self.buffer_candidates.titles.contains(&decl) {
            return (!self.in_helper
                && capacity <= u16::MAX as usize
                && s.node(decl.node).parent == s.role(self.entry.node, "body"))
            .then_some(Local::TitleBuffer);
        }
        self.buffer_candidates
            .labels
            .contains(&decl)
            .then_some(Local::LabelBuffer)
    }

    pub(super) fn label_address(&self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        raylib::buffer_address(self.r, at).is_some_and(|base| {
            s.node(base).kind == "Ident" && matches!(self.locals.get(s.text(base)), Some(Local::LabelBuffer))
        })
    }

    // Resolve the declared type of a numeric value without guessing a width
    // from its current contents. Check the value expression separately for
    // memory effects. Only explicit fields and fixed-array indices are needed.
    fn label_type(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        if !self.step(at, depth) {
            return None;
        }
        let s = &self.r.sources[at.file];
        let child = |key| s.role(at.node, key).map(|node| Ref { node, ..at });
        match s.node(at.node).kind.as_str() {
            "Ident" => {
                let sym = &self.r.symbols[self.r.symbol(at)?];
                Some(Ref {
                    node: sym.annotation?,
                    ..sym.reference
                })
            }
            "Call" => child("callee").filter(|t| values::number(self.r, *t)),
            "Index" | "Selector" => {
                let base = self.label_type(child("expr")?, depth + 1)?;
                let mut ty = self.label_underlying(base, depth + 1)?;
                let mut ts = &self.r.sources[ty.file];
                if ts.node(ty.node).kind == "PointerType" {
                    let target = Ref {
                        node: ts.role(ty.node, "elem")?,
                        ..ty
                    };
                    ty = self.label_underlying(target, depth + 1)?;
                    ts = &self.r.sources[ty.file];
                }
                let r = |node| Ref { node, ..ty };
                if s.node(at.node).kind == "Index" {
                    if ts.node(ty.node).kind != "ArrayType"
                        || !ts.node(ty.node).op.is_empty()
                        || ts.role(ty.node, "len").is_none()
                    {
                        return None;
                    }
                    return ts.role(ty.node, "elem").map(r);
                }
                if ts.node(ty.node).kind != "StructType" || ts.role(ty.node, "params").is_some() {
                    return None;
                }
                let name = s.text(child("field")?.node);
                for &f in &ts.node(ts.role(ty.node, "fields")?).children {
                    if !self.step(r(f), depth + 1) {
                        return None;
                    }
                    if ts.group(f, "names").iter().any(|n| ts.text(*n) == name) {
                        return ts.role(f, "type").map(r);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn label_underlying(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        if !self.step(at, depth) {
            return None;
        }
        match values::constant(self.r, at) {
            Some(alias) => self.label_underlying(alias, depth + 1),
            None => Some(at),
        }
    }

    fn label_number_width(&mut self, value: Ref, verb: u8, depth: usize) -> Option<usize> {
        let s = &self.r.sources[value.file];
        if s.node(value.node).kind == "Literal" && s.node(value.node).op == "integer" {
            return s.text(value.node).parse::<i64>().ok().map(|n| n.to_string().len());
        }
        // An unannotated local initialized by a single integer literal has
        // Odin's default int type throughout its lifetime (including for loops).
        if self.local(value,Local::Scalar) && self.r.symbol(value).is_some_and(|id|{
            let sym=&self.r.symbols[id];
            let src=&self.r.sources[sym.reference.file];
            sym.annotation.is_none() && !sym.parameter && !sym.result
                && matches!(src.group(sym.reference.node,"values"),[n] if src.node(*n).kind=="Literal" && src.node(*n).op=="integer")
                && src.group(sym.reference.node,"names").len()==1
        }) {return Some(20)}
        let ty = self.label_type(value, depth + 1)?;
        let ty = self.label_underlying(ty, depth + 1)?;
        let name = self.r.sources[ty.file].text(ty.node);
        if !self.r.native_builtin(ty, name) {
            return None;
        }
        Some(match name {
            "u8" | "byte" => 3,
            "i8" => 4,
            "u16" => 5,
            "i16" => 6,
            "u32" => 10,
            "i32" => 11,
            "int" | "uint" | "i64" | "u64" => 20,
            // Odin's %v uses the shortest round-tripping g conversion, with
            // fixed notation only for decimal exponents -4 through 5. These
            // bounds include sign, decimal point, exponent and nonfinite text.
            "f32" if verb == b'v' => 24,
            "f64" if verb == b'v' => 32,
            _ => return None,
        })
    }

    pub(super) fn format_label(&mut self, at: Ref, callee: Ref, depth: usize) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let args = s.group(at.node, "args");
        let (&slice, rest) = args.split_first()?;
        if s.node(slice).kind != "Slice" {
            return None;
        }
        let base = s.role(slice, "expr")?;
        if s.node(base).kind != "Ident" {
            return None;
        }
        let r = |node| Ref { node, ..at };
        if !self.local(r(base), Local::LabelBuffer) {
            return None;
        }
        let decl = self.r.symbols[self.r.symbol(r(base))?].reference;
        let capacity = self.buffer_capacity(decl, depth + 1)?;
        let name = self.r.library_member(callee, "core:fmt")?;
        if !matches!(name.as_str(), "bprint" | "bprintf") {
            return None;
        }
        if s.role(slice, "low").is_some() {
            return Some(false);
        }
        let reserves_nul = if let Some(high) = s.role(slice, "high") {
            let reserved = self.shapes.untyped_integer(r(high), depth + 1)
                    .is_some_and(|end| (0..capacity as i128).contains(&end))
                    || s.node(high).kind == "Binary" && s.node(high).op == "-"
                        && s.role(high, "left").is_some_and(|n| s.node(n).kind == "Call"
                            && s.role(n, "callee").is_some_and(|c| self.r.native_builtin(r(c), "len"))
                            && matches!(s.group(n, "args"), [v] if s.node(*v).kind == "Ident" && self.r.symbol(r(*v)) == self.r.symbol(r(base))))
                        && s.role(high, "right").and_then(|n| self.shapes.untyped_integer(r(n), depth + 1))
                            .is_some_and(|spare| (1..=capacity as i128).contains(&spare));
            if !reserved {
                return Some(false);
            }
            true
        } else {
            false
        };
        let (arg, verb, literal_bytes) = match (name.as_str(), rest) {
            ("bprint", [arg]) => (*arg, b'v', 0),
            ("bprintf", [fmt, arg]) => {
                let literal = s.text(*fmt);
                if s.node(*fmt).op != "string" || literal.len() > 4096 || !literal.is_ascii() || literal.contains('\\')
                {
                    return Some(false);
                }
                let Some(body) = literal.strip_prefix('"').and_then(|x| x.strip_suffix('"')) else {
                    return Some(false);
                };
                let Some((_, spec)) = body.split_once('%') else {
                    return Some(false);
                };
                let Some((&verb, tail)) = spec.as_bytes().split_first() else {
                    return Some(false);
                };
                if !matches!(verb, b'd' | b'v') || tail.contains(&b'%') {
                    return Some(false);
                }
                (*arg, verb, body.len() - 2)
            }
            _ => return Some(false),
        };
        let Some(width) = self.label_number_width(r(arg), verb, depth + 1) else {
            self.note(
                r(arg),
                "Vet needs a supported built-in numeric type for this formatted label.",
            );
            return Some(false);
        };
        let max_bytes = literal_bytes + width;
        if !reserves_nul && max_bytes >= capacity {
            self.note(at, format!("Vet needs a NUL terminator in this {capacity}-byte local buffer. The formatted text has an upper bound of {max_bytes} bytes. Reserve the last byte when formatting."));
            return Some(false);
        }
        Some(self.expr(r(arg), depth + 1))
    }
}

impl Check<'_, '_> {
    // A writing helper can fill every byte of this span without invalidating
    // the caller's last, zero byte. Native text export additionally requires
    // that the producer restricts writes to ASCII.
    pub(super) fn reserved_buffer(&mut self,at:Ref,depth:usize)->bool{
        let s=&self.r.sources[at.file];let r=|node|Ref{node,..at};
        if s.node(at.node).kind!="Slice" || s.role(at.node,"low").is_some(){return false}
        let (Some(base),Some(high))=(s.role(at.node,"expr"),s.role(at.node,"high"))else{return false};
        let Some(id)=self.r.symbol(r(base))else{return false};
        let Some(cap)=self.buffer_capacity(self.r.symbols[id].reference,depth+1)else{return false};
        self.local(r(base),Local::LabelBuffer) && cap>0 && (self.shapes.untyped_integer(r(high),depth+1).is_some_and(|n|0<=n && n<cap as i128) ||
            s.node(high).kind=="Binary" && s.node(high).op=="-" && s.role(high,"left").is_some_and(|l|s.node(l).kind=="Call"
                && s.role(l,"callee").is_some_and(|c|self.r.native_builtin(r(c),"len"))
                && matches!(s.group(l,"args"),[v] if s.node(*v).kind=="Ident" && self.r.symbol(r(*v))==Some(id)))
            && s.role(high,"right").is_some_and(|n|self.shapes.untyped_integer(r(n),depth+1).is_some_and(|n|n>=1&&n<=cap as i128)))
    }
    // Number of %v conversions in a constant ASCII format, composed without
    // constructing the string. Require complete conversions per fragment.
    fn ascii_format(&mut self,at:Ref,depth:usize)->Option<usize>{
        if !self.step(at,depth){return None}
        let s=&self.r.sources[at.file]; let r=|node|Ref{node,..at};
        match s.node(at.node).kind.as_str(){
            "Ident"=>self.ascii_format(values::constant(self.r,at)?,depth+1),
            "Binary" if s.node(at.node).op=="+"=>self.ascii_format(r(s.role(at.node,"left")?),depth+1)?.checked_add(self.ascii_format(r(s.role(at.node,"right")?),depth+1)?),
            "Literal" if s.node(at.node).op=="string"=>{
                let lit=s.text(at.node).strip_prefix('"')?.strip_suffix('"')?;
                (lit.len()<=4096 && lit.is_ascii() && !lit.contains(['\\','\0']) && lit.split('%').skip(1).all(|v|v.starts_with('v'))).then(||lit.matches('%').count())
            } _=>None
        }
    }
    pub(super) fn buffer_format(&mut self,at:Ref,depth:usize)->bool{
        let s=&self.r.sources[at.file];if s.node(at.node).kind!="Call"{return false}
        let r=|node|Ref{node,..at};let [b,fmt,rest @ ..]=s.group(at.node,"args")else{return false};
        self.local(r(*b),Local::FormatBuffer) && s.role(at.node,"callee").is_some_and(|c|self.r.library_member(r(c),"core:fmt").as_deref()==Some("bprintf"))
            && self.ascii_format(r(*fmt),depth+1)==Some(rest.len())
            && rest.iter().all(|v|self.label_number_width(r(*v),b'v',depth+1).is_some() && self.expr(r(*v),depth+1))
    }
    pub(super) fn local_buffer_call(&mut self,at:Ref,c:Ref,depth:usize)->bool{
        let s=&self.r.sources[at.file];let [arg]=s.group(at.node,"args")else{return false};let v=Ref{node:*arg,..at};
        if self.r.native_builtin(c,"len"){
            if self.local(v,Local::FormatBuffer) || self.local(v,Local::FormattedText){return true}
            if s.node(*arg).kind!="Call" || !matches!(s.group(*arg,"args"),[b] if self.reserved_buffer(Ref{node:*b,..at},depth+1)){return false}
            return self.called_body(v,depth+1).is_some_and(|p|self.string_result(p) && self.check_helper(p,s.group(*arg,"args"),v,depth+1,Some(Results::BufferText)))
        }
        self.local(v,Local::FormattedText) && self.r.library_member(c,"core:os").as_deref()==Some("exists")
    }
}
