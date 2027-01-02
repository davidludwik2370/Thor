import ThorIndexSource

/- Join the two independent inputs to the lowering boundary. File positions
   are zero-based byte offsets. The adapter supplies the actual frontend
   roles and declarations, not the contents of the emitted call. -/
namespace ThorIndexRoute
open ThorInput ThorIndexSource
open ThorIndexBytes (Example raw)

-- Local settings from the Index, Return, Block and Procedure, followed by
-- the setting from the procedure type. The first nonzero setting wins.
def inherited : List Int → Int → Int
  | [], fallback => fallback
  | v::vs, fallback => if v = 0 then inherited vs fallback else v

theorem nearest (outer : List Int) (typeMode v : Int) (h : v ≠ 0) (n : Nat) :
    inherited (List.replicate n 0 ++ v::outer) typeMode = v := by
  induction n with
  | zero => simp [inherited,h]
  | succ n ih => simpa [List.replicate_succ,inherited] using ih

inductive Shape where
  | slice | other
  deriving DecidableEq

-- An ordered conjunction. The same tests produce the guard spelling and
-- determine whether the saved-header route consumes the bound node.
inductive Test where
  | index | value | slice
  deriving DecidableEq

def holds (index pointer : Bool) (shape : Shape) : Test → Bool
  | .index => index
  | .value => !pointer
  | .slice => shape == .slice

def rust : Test → String
  | .index => "index"
  | .value => "!pointer"
  | .slice => "matches!(shape, Type::Slice(_))"

def decision := [Test.index, .value, .slice]

def select (index pointer : Bool) (shape : Shape) (bound : Option α) : Option α :=
  if decision.all (holds index pointer shape) then bound else none

theorem selected {index pointer shape} {bound : Option α} {b : α} :
    select index pointer shape bound = some b ↔
      index = true ∧ pointer = false ∧ shape = .slice ∧ bound = some b := by
  cases index <;> cases pointer <;> cases shape <;> simp [select,decision,holds]

abbrev Span := Nat × Nat

def field (src : Bytes) (span : Span) :=
  (src.drop span.1).take (span.2 - span.1)

-- The adapter checks the enclosing node kinds and all parent links,
-- including the single-result Return and ordinary by-value parameters.
structure Packet where
  name : Span
  brace : Nat
  decls : List (Span × Ty)
  value : Span
  base : Span
  bound : Span
  negative : Bool
  modes : List Int
  typeMode : Int
  deriving DecidableEq, Repr

def environment (src : Bytes) (p : Packet) : Bindings :=
  (p.decls.zipIdx.map (fun ((span,ty),id) => (field src span,id,ty))).reverse

def route (src : Bytes) (p : Packet) : Option Site := do
  guard (p.modes.length == 4 && inherited p.modes p.typeMode != -1)
  let env := environment src p
  let b := field src p.base
  let (slot,ty) ← env.lookup b
  let shape := if ty == .slice then Shape.slice else Shape.other
  let i ← select true false shape (some p.bound)
  let a := field src i
  let arg ← if p.negative then do
      let 45::ds := a | none
      guard (!ds.isEmpty && ds.all digit && ds.any (· != 48))
      some (Bound.negative ds)
    else do
      let (x,.int) ← env.lookup a | none
      some (Bound.variable a x)
  return ⟨p.brace+1,p.value.1,p.value.2,i.1,field src p.name,env,b,slot,arg⟩

-- Recover spans from declaration tokens and the return itself. Merely
-- looking up the bytes in each span would accept a declaration in place
-- of a same-spelled use. This grammar has no local mode directives.
def fromSource (src : Bytes) : Option Packet := do
  let [p,_] ← derive false src | none
  let ev ← p.events.getLast?
  guard (p.events.dropLast.all formal)
  let ts ← scan src 0 [] []
  guard (eraseMarkers ts |>.isEmpty)
  let ret::b::bracket::idx::rest := ts.dropWhile (·.pos ≤ p.opening) | none
  guard (ret.text == word "return" && bracket.text == [91])
  let negative := idx.text == [45]
  let (last,close) ← match negative, rest with
    | true, n::r::_ => some (n,r)
    | false, r::_ => some (idx,r)
    | _, _ => none
  guard (close.text == [93])
  let decls := ev.locals.reverse.map fun x => ((x.position,x.position + x.name.length),x.ty)
  return ⟨(p.position,p.position + p.name.length),p.opening,decls,
    (b.pos,close.pos+1),(b.pos,b.pos+b.text.length),(idx.pos,last.pos+last.text.length),
    negative,[0,0,0,0],0⟩

def extract (src : Bytes) (p : Packet) : Option Site :=
  if fromSource src = some p then route src p else none

theorem anchored {src p s} (h : extract src p = some s) :
    fromSource src = some p ∧ route src p = some s := by
  unfold extract at h
  split at h
  · exact ⟨by assumption,h⟩
  · contradiction

def packet (e : Example) : Packet :=
  match e with
  | .last => ⟨(13,17),44,[((26,28),.slice)],(53,59),(53,55),(56,58),true,[0,0,0,0],0⟩
  | _ => ⟨(13,17),56,[((26,28),.slice),((30,32),.slice),((41,42),.int)],
          (65,70),(65,67),(68,69),false,[0,0,0,0],0⟩

theorem projected_packet (e : Example) : fromSource (raw e) = some (packet e) := by
  cases e <;> decide +kernel

theorem agree (e : Example) : extract (raw e) (packet e) = project (raw e) := by
  rw [projected,extract,projected_packet,ite_eq_left rfl]
  cases e <;> decide +kernel

-- The two exact excerpts cover mode inheritance and the terminal value-read
-- dispatch. Anchor offsets are in characters and are intentionally reviewed
-- on changes to this source. Earlier exits are checked at the file boundary.
def access := include_str "../rust/src/access.rs"

def excerpt (start count : Nat) :=
  String.ofList ((access.toList.drop start).take count)

def modeSource :=
  "pub(super) fn checking_state(&self, id: NodeId, key: &str) -> i64 {\n" ++
  "        for site in std::iter::once(id).chain(self.source.ancestors(id)) {\n" ++
  "            let node = self.source.node(site);\n" ++
  "            let state = node.data[key].as_i64().unwrap_or_default();\n" ++
  "            if state != 0 { return state; }\n" ++
  "            if node.kind == \"Procedure\" {\n" ++
  "                return self.source.role(site, \"type\")\n" ++
  "                    .and_then(|typ| self.source.node(typ).data[key].as_i64())\n" ++
  "                    .unwrap_or_default();\n" ++
  "            }\n" ++
  "        }\n" ++
  "        0\n" ++
  "    }\n"

def dispatchSource (tests : List Test) :=
  "let p = format!(\"{}access_{}_\", self.prefix, self.source.node(id).span.start);\n" ++
  "        let (name, mut args) = self.closed(\n" ++
  "            id,\n" ++
  "            if pointer { \"address\" } else { \"access\" },\n" ++
  "            Some(\"\"),\n" ++
  "            |this| {\n" ++
  "                let addr=this.addressable(base)?;\n" ++
  "                let typ = this.typ(base);\n" ++
  "                let shape = typ.storage_shape();\n" ++
  "                // A slice value always saves a header, never an array borrow.\n" ++
  "                // Keep the type-only witness and capture machinery shared.\n" ++
  "                if " ++ String.intercalate " && " (tests.map rust) ++ " {\n" ++
  "                    if let Some(bound) = bounds[0] {\n" ++
  "                        let len = this.native(\"len\");\n" ++
  "                        let body = index_read::slice_read(this, id, base, bound, &p, &module, &len)?;\n" ++
  "                        return Ok(match this.transfer_tail(id) {\n" ++
  "                            Some(ok) => Code::concat([body, ok]),\n" ++
  "                            None => body,\n" ++
  "                        });\n" ++
  "                    }\n" ++
  "                }\n"

set_option maxRecDepth 48000 in
set_option maxHeartbeats 3000000 in
theorem installed : excerpt 209 559 = modeSource ∧ excerpt 21600 1058 = dispatchSource decision := by
  decide +kernel

-- The signed guard alone would still match if the runtime exported a
-- different overload group. Keep the two entry points, the alternative
-- constraints and the slice type witness tied to the imported module.
def runtimeLines (src : String) :=
  (src.toList.splitOn '\n').filterMap fun line =>
    if ["package ", "normalize_unsigned ::", "normalize_enum ::", "normalize ::",
        "slice_element ::", "element ::"].any (fun key => key.toList.isPrefixOf line)
    then some (String.ofList line) else none

def sequenceModule := include_str "../runtime/sequence/sequence.odin"

def interfaceLines :=
  ["package thor_sequence",
   "normalize_unsigned :: proc \"contextless\"(length: int, index: $I, location:=#caller_location, checked:=true) -> I where intrinsics.type_is_integer(I) && intrinsics.type_is_unsigned(I) {",
   "normalize_enum :: proc \"contextless\"(length: int, index: $I, location:=#caller_location, checked:=true) -> I where intrinsics.type_is_enum(I) {",
   "normalize :: proc{normalize_signed,normalize_unsigned,normalize_enum}",
   "slice_element :: proc \"contextless\"(value: $A/[]$E) -> E { return {} }",
   "element :: proc{array_element,slice_element,dynamic_element,fixed_element,map_element,string_element,multi_element,pointer_array_element,pointer_slice_element,pointer_dynamic_element,pointer_fixed_element,pointer_map_element,pointer_string_element,soa_slice_element,soa_array_element,soa_dynamic_element,enumerated_element}"]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem linked : runtimeLines sequenceModule = interfaceLines ∧
    ThorIndexBridge.signedDeclaration sequenceModule =
      ThorIndexBridge.guardText ThorIndexBridge.standard := by
  exact ⟨by decide +kernel, ThorIndexBridge.runtime_source⟩

end ThorIndexRoute
