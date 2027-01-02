import ThorIndexRows

/- A restricted interpreter for access(), up to the call to slice_read.
   The current domain is a direct single-result return, with no enclosing
   lvalue, type operand, address capture, native override or migration.
   A diversion means "outside the pilot", not a compiler diagnostic. -/
namespace ThorIndexDispatch
open ThorInput ThorIndexSource ThorIndexRoute ThorIndexFrontend ThorIndexRows
open ThorIndexBytes (raw Example)

inductive Key where
  | fixed (value : Int)
  | formalInt | nonnegativeRange | unsigned | unsignedCall | unsignedWide | enumeration | untypedComposite
  deriving DecidableEq

def needs (migrated : Bool) (key : Key) : Bool :=
  !migrated && match key with
  | .fixed i => i < 0
  | .formalInt | .unsignedCall | .unsignedWide => true
  | _ => false

inductive Storage where
  | slice | fixedArray | literalString | map | pointer | enumeration | scalar
  deriving DecidableEq

structure Context where
  storage : Storage
  key : Key
  results : Nat
  values : Nat
  index : Bool
  writing : Bool
  native : Bool
  migrated : Bool
  typeOperand : Bool
  addressedAssertion : Bool
  constant : Bool
  byRefRow : Bool
  deriving DecidableEq

inductive Gate where
  | assertion | typeUse | special | nonSequence | optional | compound
  | skip | knownLength | constant | row
  deriving DecidableEq

def order : List Gate :=
  [.assertion,.typeUse,.special,.nonSequence,.optional,.compound,.skip,
   .knownLength,.constant,.row]

-- For non-pilot inputs we need only a sufficient reason to leave this
-- route, not the compiler's subsequent choice of alternative lowering.
def diverts (c : Context) : Gate → Bool
  | .assertion => c.addressedAssertion
  | .typeUse => c.typeOperand
  | .special => c.native || [Storage.map,.enumeration,.pointer].contains c.storage
  | .nonSequence => ![Storage.slice,.fixedArray,.literalString].contains c.storage
  | .optional => c.index && c.values == 1 && c.results > 1 && !c.writing
  | .compound => c.index && c.key == .untypedComposite
  | .skip => !needs c.migrated c.key
  | .knownLength => c.storage == .fixedArray || c.storage == .literalString
  | .constant => c.constant
  | .row => c.index && c.storage == .fixedArray && c.byRefRow

def choose (c : Context) (arg : Option α) :=
  if order.any (diverts c) then none
  else select c.index (c.index && c.writing)
    (if c.storage == .slice then .slice else .other) arg

theorem reaches {c : Context} {arg : Option α} {b} :
    choose c arg = some b ↔
      (∀ g ∈ order, diverts c g = false) ∧ c.index = true ∧ c.writing = false ∧
      c.storage = .slice ∧ arg = some b := by
  simp only [choose]
  split
  · rename_i stop
    obtain ⟨g,mem,divert⟩ := List.any_eq_true.mp stop
    simp [show ¬(∀ g ∈ order, diverts c g = false) from
      fun h => Bool.false_ne_true ((h g mem).symm.trans divert)]
  · rename_i pass
    have free : ∀ g ∈ order, diverts c g = false := by simpa using pass
    rw [selected]
    cases c.index <;> simp
    exact fun _ _ _ => free

-- Recover the arities, base storage and key from the same role indices
-- used by the frontend. No emitted Odin, expected slot or case tag here.
def context (src : Bytes) (w : Wire) (ls : Links) (p : Packet) : Option Context := do
  let id ← one (w.zipIdx.filterMap fun (n,i) => if n.kind == "Index" then some i else none)
  let ret ← up w id "Return"
  let proc ← up w (← up w ret "Block") "Procedure"
  let result ← role w ls (← role w ls proc "type") "results"
  let env := environment src p
  let (_,ty) ← env.lookup (field src p.base)
  let j ← role w ls id "index"
  let node ← w[j]?
  let name := field src node.span
  let key ← if node.kind == "Unary" && node.op == "-" then do
      let 45::digits := name | none
      let n := digits.foldl (fun a d => a * 10 + (d - 48)) 0
      some (Key.fixed (-Int.ofNat n))
    else do
      let (_,.int) ← env.lookup name | none
      some Key.formalInt
  let values ← group w ls ret "values"
  return {
    storage := if ty == .slice then .slice else .scalar
    key, results := (children w result).length, values := values.length
    index := (← w[id]?).kind == "Index"
    writing := false, native := false, migrated := false, typeOperand := false
    addressedAssertion := false, constant := false, byRefRow := false }

def dispatch (src : Bytes) (w : Wire) (p : Packet) : Option Site := do
  let c ← context src w (normalize w) p
  choose c (extract src p)

set_option maxRecDepth 48000
set_option maxHeartbeats 6000000

theorem enters (e : Example) :
    dispatch (raw e) (rows e) (packet e) = some (expected e) := by
  cases e <;> decide +kernel

theorem bypassed {src w p s} (ok : dispatch src w p = some s) :
    extract src p = some s ∧ ∃ c, context src w (normalize w) p = some c ∧
      ∀ g ∈ order, diverts c g = false := by
  obtain ⟨c,atC,chosen⟩ := Option.bind_eq_some_iff.mp ok
  have all := reaches.mp chosen
  exact ⟨all.2.2.2.2,c,atC,all.1⟩

-- Production syntax
-- Render each gate with its early exit and even the bodies unreachable
-- on slices, so an inserted statement cannot hide in a gap.
def spell : Gate → String
  | .assertion => r###"        if self.source.ancestors(id).take_while(|parent| {
            matches!(self.source.node(*parent).kind.as_str(), "Paren" | "TypeAssertion" | "Unary")
        }).any(|parent| self.source.node(parent).kind == "TypeAssertion"
            && self.source.node(parent).parent.is_some_and(|owner| self.source.node(owner).kind == "Unary" && self.source.node(owner).op == "&")) {
            return Ok(None);
        }
"###
  | .typeUse => r###"        if self.index_uses_type_operand(id) {
            return Ok(None);
        }
"###
  | .special => r###"        let typ = self.typ(base);
        if self.native_access.contains(&id)
            || matches!(typ, Type::Map { .. } | Type::Enum(_) | Type::Pointer(_))
        {
            return Ok(None);
        }
"###
  | .nonSequence => r###"        let index = self.source.node(id).kind == "Index";
        if !typ.is_sequence() && !typ.is_unknown() {
            return Ok(None);
        }
"###
  | .optional => r###"        if index && self.optional_access(id) && !self.write_access(id) {
            return Ok(None);
        }
"###
  | .compound => r###"        let bounds = if index {
            vec![self.source.role(id, "index")]
        } else {
            vec![self.source.role(id, "low"), self.source.role(id, "high")]
        };
        if index && bounds[0].is_some_and(|mut key| {
            while self.source.node(key).kind == "Paren" {
                let Some(inner) = self.source.role(key, "expr") else { break; };
                key = inner;
            }
            self.source.node(key).kind == "Compound" && self.source.role(key, "type").is_none()
        }) {
            // Untyped composite keys obtain their type from the native map.
            return Ok(None);
        }
"###
  | .skip => r###"        if !bounds
            .iter()
            .flatten()
            .any(|bound| self.needs_bound(*bound))
        {
            return Ok(None);
        }
"###
  | .knownLength => r###"        let known_length = match typ.storage_shape() {
            Type::Array { length, .. } => *length,
            // Odin indexes UTF-8 strings in bytes. Do not apply that rule
            // to string16, C strings or literals we cannot decode exactly.
            Type::String { name, .. } if name == "string" => {
                match self.resolver.constant_value(self.reference(base), &Default::default(), None) {
                    Some(crate::semantics::Constant::Text(text)) => Some(text.len() as i128),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(length) = known_length.filter(|n| *n >= 0) {
            if index {
                if let Some(value) = self
                    .resolver
                    .constant_int(self.reference(bounds[0].unwrap()))
                {
                    let normalized = if value < 0 { length + value } else { value };
                    if normalized < 0 {
                        return Ok(Some(self.error_token(bounds[0].unwrap(),&format!("Negative sequence index {value} is out of bounds for length {length}."))));
                    }
                    let original = self.render(base, None, constant)?;
                    return Ok(Some(
                        Code::concat([
                            self.g("(", id),
                            original,
                            self.g(format!(")[{normalized}]"), id),
                        ])
                        .expansion(&self.source.path, self.source.node(id).span),
                    ));
                }
            } else {
                // The helper used to normalize signed endpoints hides both
                // constants from Odin. Check only what the fixed length proves.
                let mut lower = None;
                for (i, bound) in bounds.iter().enumerate() {
                    let Some(bound) = *bound else { continue };
                    let Some(value) = self.resolver.constant_int(self.reference(bound)) else {
                        continue;
                    };
                    let endpoint = if value < 0 { length + value } else { value };
                    if !(0..=length).contains(&endpoint) {
                        let side = if i == 0 { "lower" } else { "upper" };
                        return Ok(Some(self.error_token(bound, &format!(
                            "The {side} slice bound {value} is out of bounds for length {length}."
                        ))));
                    }
                    if i == 0 {
                        lower = Some(endpoint);
                    } else if let Some(lo) = lower.filter(|lo| *lo > endpoint) {
                        return Ok(Some(self.error_token(bound, &format!(
                            "The slice starts at {lo} and ends at {endpoint} after resolving negative bounds. The end must be at least the start."
                        ))));
                    }
                }
            }
        }
"###
  | .constant => r###"        if constant {
            let base_code = self.render(base, None, true)?;
            let base_text = base_code.clone().finish().text;
            let mut code = vec![self.g("(", id), base_code, self.g(")[", id)];
            for (i, bound) in bounds.iter().enumerate() {
                if i > 0 {
                    code.push(self.g(":", id));
                }
                if let Some(bound) = bound {
                    let value = self.render(*bound, None, true)?;
                    let typ = self.typ(*bound);
                    if self.needs_bound(*bound)
                        && !matches!(typ,Type::Scalar{name,..} if name.starts_with('u'))
                    {
                        let len = self.native("len");
                        let i128 = self.native("i128");
                        code.extend([
                            self.g(format!("({i128}({len}({base_text}))+{i128}("), *bound),
                            value.clone(),
                            self.g(format!(") when {i128}("), *bound),
                            value.clone(),
                            self.g(format!(")<0 else {i128}("), *bound),
                            value,
                            self.g("))", *bound),
                        ]);
                    } else {
                        code.push(value);
                    }
                }
            }
            code.push(self.g("]", id));
            return Ok(Some(Code::concat(code)));
        }
"###
  | .row => r###"        if index {
            if let Some(symbol) = self.resolver.symbol(self.reference(base)) {
                let symbol = &self.resolver.symbols[symbol];
                let source = &self.resolver.sources[symbol.reference.file];
                let by_reference_row = source.node(symbol.reference.node).kind == "Range"
                    && symbol.index == 0 && source.node(symbol.name_node).kind == "Unary"
                    && source.node(symbol.name_node).op == "&";
                let shape = typ.storage_shape();
                if let Type::Array {length:Some(length), ..} = shape {
                    if by_reference_row {
                        // Native SOA array rows use a proxy lvalue. Keep its
                        // index syntax intact instead of reborrowing the row
                        // inside a generated procedure.
                        let length = *length;
                        let original = self.render(base, None, false)?;
                        let bound = bounds[0].unwrap();
                        let value = self.render(bound, None, false)?;
                        let sequence = self.module("sequence");
                        return Ok(Some(Code::concat([
                            original,
                            self.g(format!("[{sequence}.normalize({length},"), id),
                            value,
                            self.g(format!(",{},checked={})]",self.source_location(bound),
                                self.checking_state(id,"bounds_check") != -1),id),
                        ])));
                    }
                }
            }
        }
"###

def render (gs : List Gate) :=
  r###"    pub(super) fn access(&mut self, id: NodeId, constant: bool) -> Result<Option<Code>> {
        let base = self.role(id, "expr")?;
"### ++ String.join (gs.map spell) ++
  r###"        let pointer = index && self.write_access(id);
        let module = self.module("sequence");
        let original = self.query_value(base)?;
        let type_of = self.native("type_of");
        let result = if pointer {
            // Infer the element type without taking an address in an
            // unevaluated witness. Nested polymorphic accesses can otherwise
            // require their pointer type before Odin has inferred it.
            Code::concat([
                self.g(format!("^{type_of}({module}.element("), id),
                original,
                self.g("))", id),
            ])
        } else if index {
            Code::concat([
                self.g(format!("{type_of}({module}.element("), id),
                original,
                self.g("))", id),
            ])
        } else {
            self.default = true;
            Code::concat([
                self.g(format!("{type_of}({}default_value((", self.prefix), id),
                original,
                self.g(")[:0]))", id),
            ])
        };
        "### ++ dispatchSource decision

theorem installed_path :
    excerpt 12449 10209 = render order := by
  decide +kernel

-- Pin the mode-specific helpers as well as their call sites.
theorem installed_helpers :
    excerpt 1706 2422 = r###"    pub(super) fn needs_bound(&mut self, mut id: NodeId) -> bool {
        // Translated Odin commands leave both index arithmetic and its checking
        // policy to the backend, including in generic code and slice endpoints.
        if self.odin_sequence_bounds {
            return false;
        }
        while self.source.node(id).kind == "Paren" {
            let Some(expr) = self.source.role(id, "expr") else {
                break;
            };
            id = expr;
        }
        if let Some(value) = self.resolver.constant_int(self.reference(id)) {
            return value < 0;
        }
        if self.source.node(id).kind == "ImplicitSelector" {
            return false;
        }
        let typ = self.typ(id);
        if let Some(symbol) = self.resolver.symbol(self.reference(id)).filter(|_|
            matches!(&typ, Type::Scalar {name,..} if matches!(name.as_str(), "int" | "i8" | "i16" | "i32" | "u8" | "u16" | "u32"))) {
            let symbol = self.resolver.symbols[symbol].clone();
            let source = &self.resolver.sources[symbol.reference.file];
            if source.node(symbol.reference.node).kind == "Range" && symbol.index == 0
                && source.node(symbol.name_node).kind == "Ident" {
                if let Some(interval) = source.role(symbol.reference.node, "expr") {
                    if source.node(interval).kind == "Binary" && source.node(interval).op == "..<" {
                        if let Some(start) = source.role(interval, "left") {
                            if self.resolver.constant_int(Ref {file:symbol.reference.file,node:start})
                                .is_some_and(|start| start >= 0) {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        match typ {
            Type::Enum(_) => false,
            Type::Scalar { name, .. } if name.starts_with('u') => {
                // A call in an unsigned endpoint may rebind the base. Preserve
                // the original header even when no signed adjustment is needed.
                let effect = self.source.node(id).kind == "Call"
                    || self.source.descendants(id).any(|n| self.source.node(n).kind == "Call");
                index_policy::save_unsigned(name.starts_with("u128"), effect)
            }
            _ => true,
        }
    }
"### ∧
    excerpt 5571 2526 = r###"    pub(super) fn write_access(&mut self, id: NodeId) -> bool {
        if self.address_nodes.contains(&id) {
            return true;
        }
        let mut child = id;
        for parent in self.source.ancestors(id) {
            let direct = child;
            child = parent;
            let forced = self.address_nodes.contains(&parent);
            if matches!(self.source.node(parent).kind.as_str(), "Index" | "Slice" | "Deref") {
                if let Some(base) = self.source.role(parent, "expr") {
                    // Only the base projects storage. A key or endpoint remains
                    // a read even if an outer write needs the element address.
                    let typ = self.typ(base);
                    let mut shape = &typ;
                    while let Type::Nominal(_, inner) | Type::Soa(inner) | Type::SoaStorage(inner) = shape { shape = inner; }
                    let header = matches!(shape, Type::Slice(_) | Type::Dynamic(_) | Type::Pointer(_));
                    if let Some(address) = index_policy::edge(base == direct, forced, header,
                        self.source.node(parent).kind == "Slice") {
                        return address;
                    }
                }
            } else if forced {
                return true;
            }
            let node = self.source.node(parent);
            match node.kind.as_str() {
                "Assignment" => {
                    if let Some(switch)=self.source.node(parent).parent.filter(|owner|self.source.node(*owner).kind=="TypeSwitch"){
                        return self.source.group(switch,"names").iter().any(|name|self.source.node(*name).kind=="Unary"&&self.source.node(*name).op=="&");
                    }
                    return self.source.group(parent, "lhs").iter().any(|lhs| {
                        self.source
                            .node(*lhs)
                            .span
                            .contains(self.source.node(id).span)
                    })
                }
                "Unary" if node.op == "&" => return true,
                "Range" => {
                    return self.source.group(parent, "names").iter().any(|name| {
                        self.source.node(*name).kind == "Unary" && self.source.node(*name).op == "&"
                    })
                }
                "Slice" => return true,
                "Paren" | "Selector" | "Index" | "Deref" => {}
                _ => return false,
            }
        }
        false
    }
"### ∧
    excerpt 10373 2076 = r###"    fn optional_access(&self, mut id: NodeId) -> bool {
        while let Some(parent) = self
            .source
            .node(id)
            .parent
            .filter(|parent| self.source.node(*parent).kind == "Paren")
        {
            id = parent;
        }
        let Some(parent) = self.source.node(id).parent else {
            return false;
        };
        match self.source.node(parent).kind.as_str() {
            // Only the status-producing operand is in optional lookup context.
            // A sequence index on the fallback side still normalizes negatives.
            "OrElse" => self.source.role(parent, "x") == Some(id),
            "OrReturn" | "OrBranch" | "OrPanic" => self.source.role(parent, "expr") == Some(id),
            "Declaration" => {
                self.source.group(parent, "names").len() > 1
                    && self.source.group(parent, "values").len() == 1
            }
            "Assignment" => {
                self.source.group(parent, "lhs").len() > 1
                    && self.source.group(parent, "rhs").len() == 1
            }
            "Return" => {
                self.source.group(parent, "values").len() == 1
                    && self
                        .source
                        .ancestors(parent)
                        .find(|owner| self.source.node(*owner).kind == "Procedure")
                        .and_then(|owner| self.source.role(owner, "type"))
                        .is_some_and(|signature| {
                            self.resolver
                                .fields(self.reference(signature), "results")
                                .len()
                                > 1
                        })
            }
            _ => false,
        }
    }
    pub(super) fn index_uses_type_operand(&self, id: NodeId) -> bool {
        matches!(self.source.node(id).kind.as_str(), "Index" | "Slice")
            && self.source.role(id, "expr").is_some_and(|base| {
                self.resolver.known_type_operand(self.reference(base))
            })
    }
"### := by
  decide +kernel

end ThorIndexDispatch
