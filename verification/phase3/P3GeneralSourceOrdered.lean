import P3GeneralSourceInline

namespace Production.Standard.General.Source.Raw.Types
open PartC (Site)
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

-- Signature formation reads one lexical prefix at a time. The state
-- has no store, job list or caller environment.
structure Reader where
  read : Prefix → Tree → Option (Part × List Mention)
  lookup : Lookup
  layouts : Layouts

def Reader.atPrefix (r : Reader) (bs : Prefix) (t : Tree) : Option Part := do
  let (v,notes) ← r.read bs t
  guard (notes.all fun m => m.transfers.isEmpty && m.request.isNone)
  return v

structure Progress where
  bindings : Prefix := []
  cursor : Nat := 0
  inputs : List Field := []
  erased : List Nat := []
  constants : List (Nat × Field) := []
  values : List (Nat × Site × PartC.Value) := []
  notes : List Mention := []

-- Only grouping can intervene between the query and the call of
-- an earlier parameter. This is a declaration rule even when every
-- caller supplies the type or the template has no instances.
def callbackName (q : Tree) : Option Tree := do
  let call ← queryCall q
  let name ← ungroup (← child call "callee")
  guard ((header name).kind == "Ident")
  return name

def defaultFault (sig : Tree) : Option (String × Tree) := do
  let mut earlier : List String := []
  for f in ← formals sig do
    if typeParameter f then
      if let some expr := child f "default" then
        let q ← ungroup expr
        if (header q).kind != "Call" then return ("call-type",q)
        let some name := callbackName q | return ("call-query",q)
        if !earlier.contains (header name).name then return ("call-type",name)
    else
      earlier := earlier ++ (← fieldNames f).filter (· != "_")
  none

def noCallee (v : Part) : Bool :=
  match v.known with
  | some (.fixed ..) | some (.dynamic ..) | some (.slice ..) |
    some (.map ..) | some (.aggregate "struct" _) => true
  | _ => Family.decidableInput v

-- Share the declaration-site lookup for the symbolic signature,
-- each specialization and diagnostics. A missing lookup cannot decide
-- an overload. A resolved non-intrinsic or non-callable can.
def queryBinding (read : Reader) (bs : Prefix) (expr : Tree) : Option (Except Tree Bound) := do
  let q ← ungroup expr
  guard ((header q).kind == "Call")
  let callee ← child q "callee"
  let .query ← read.atPrefix bs callee | return .error callee
  let name ← callbackName q
  let entry ← bs.findName (header name).name
  if noCallee entry.meaning then return .error name
  return .ok entry

def queryHead (read : Reader) (bs : Prefix) (expr : Tree) : Option (Option Prototype) := do
  let .ok b ← queryBinding read bs expr | return none
  let .target h := b.meaning | none
  return some h

-- An explicit choice suppresses evaluation of the default operand.
-- Independently check the callback result interface. Several results
-- may be renamed but never reordered or converted to another type.
def compatibleResult (lookup : Lookup) (rs : List (Result Ground)) (ty : Ground) :
    Option Bool := do
  match rs with
  | [] => return false
  | [r] => return ty == r.type
  | _ => return (← members lookup ty).map Prod.snd == rs.map Result.type

theorem resultOrder {lookup a b rs ty}
    (ok : compatibleResult lookup (a::b::rs) ty = some true) :
    ∃ fields, members lookup ty = some fields ∧
      fields.map Prod.snd = (a::b::rs).map Result.type := by
  simpa [compatibleResult,bind,Option.bind_eq_some_iff] using ok

-- A known disagreement removes this candidate. Missing type or
-- nominal field information cannot remove it from an overload group.
-- The inner option is viability, as in bindInputs below.
def dependentChoice (read : Reader) (bs : Prefix) (expr : Tree) (actual : Option Supplied) :
    Option (Option (Part × List Mention)) := do
  let some h ← queryHead read bs expr | return none
  let rs := h.head.outputs
  if rs.isEmpty then return none
  match actual with
  | none =>
    if !decide ((Application.fields rs).map Prod.fst).Nodup then return none
    let (answer,notes) ← read.read bs expr
    return some (← chooseType none (fun _ => some answer),notes)
  | some v =>
    -- Do not select an application inside an overridden default.
    let selected ← chooseType (some v) fun _ => none
    let ty ← selected.ground
    let fits ← compatibleResult read.lookup rs ty <|> (match ty with
      | .declared .. => none
      | _ => some false)
    if fits then return some (selected,[])
    return none

def stageType (read : Reader) (u : Frontend.Unit) (x : Progress)
    (f n : Tree) (actual : Option Supplied) : Option (Option Progress) := do
  let ty ← child f "type"
  guard (typeParameter f && (children ty).isEmpty)
  guard (!(details f).promoted && (← modifier u n) == .inferred)
  let some (selected,notes) ← (if ((header f).wire.roles.lookup "default").isSome then do
      dependentChoice read x.bindings (← child f "default") actual
    else do pure (some (← chooseType actual (fun _ => none),[]))) | return none
  let bs ← x.bindings.add u n selected
  return some {x with
    bindings := bs, cursor := x.cursor + 1, erased := x.erased ++ [x.cursor],
    notes := x.notes ++ notes}

-- Reuse the same conversion boundaries as a concrete candidate.
-- A possible conversion, contextual argument, or missing type does
-- not license removing this candidate from the comparison.
def Supplied.conflict (dst : Ground) : Supplied → Bool
  | .type .. => dst != .native "typeid" && dst != .native "any"
  | .value ty _ => (Family.typedFloor ty dst).isNone
  | .predicate => (Family.grade .predicate [dst]).isNone
  | .constant x => (Family.grade (.exact x) [dst]).isNone
  | _ => false

-- A table is not itself callable. Keep the formal names and defaults
-- of its declared element for later indexing, even in a result type.
def parameterView (p : Field) (original : Option Prototype) : Part :=
  match tableElement p.type, p.callable with
  | some elem, some h =>
    if elem == h.head.signature.key then .tableValue p.type h else .value p.type
  | some _, none => .value p.type
  | none, _ => match original <|> p.callback with
    | some h => .target h
    | none => .value p.type

theorem parameterTable {p : Field} {h : Prototype} (original)
    (declared : p.callable = some h)
    (table : tableElement p.type = some h.head.signature.key) :
    parameterView p original = .tableValue p.type h ∧
    (parameterView p original).selected = none := by
  simp [parameterView,declared,table,Part.selected]

def valueBinding (b : Prefix) (u : Frontend.Unit) (p : Field) (n : Tree)
    (original : Option Prototype) : Option Prefix := do
  if p.name == "_" then return b
  guard ((header n).name == p.name && site u n == p.pos)
  b.add u n (parameterView p original)

-- The slash constrains the witnessed type, not a conversion of the
-- argument. Strip only the outer nominal wrapper. Nested components
-- keep their identities. A possible adaptation is not a proof of
-- either conformance or nonconformance.
def sameShape (a b : Ground) : Option Bool :=
  if a == b then some true else
  match a,b with
  | .fixed n x,.fixed m y => if n != m then some false else sameShape x y
  | .slice x,.slice y | .dynamic x,.dynamic y => sameShape x y
  | .map k x,.map l y => do
    if !(← sameShape k l) then return false
    sameShape x y
  | .pointer ..,.pointer .. => none
  | _,_ => if Family.mayCoincide a b then none else some false

def conforms (layouts : Layouts) (actual constraint : Ground) : Option Bool := do
  let base := Inference.projectPart layouts .representation
  sameShape (← base actual) (← base constraint)

theorem sameBase {layouts actual constraint base}
    (left : Inference.projectPart layouts .representation actual = some base)
    (right : Inference.projectPart layouts .representation constraint = some base) :
    conforms layouts actual constraint = some true := by
  simp [conforms,left,right]
  rw [sameShape.eq_def]
  simp

-- At the root an untyped literal offers its default type directly
-- to the written pattern. A typed value instead compares base types.
-- Thus 1 and int(1) can select different overloads for $S/DistinctInt.
-- Nested witnesses already have types from the enclosing projection.
def matchesConstraint (layouts : Layouts) (arg : Supplied) (h : Hole)
    (actual constraint : Ground) : Option Bool :=
  let untyped := match arg with
    | .constant x => x.type?.isNone
    | .predicate => true
    | _ => false
  if h.path.isEmpty && untyped then sameShape actual constraint
  else conforms layouts actual constraint

-- Bind the entire type and its projected components first. Then
-- read each specialization under those substitutions. For instance
-- $A/[2]$E demands both an E and an array of exactly length two.
def Reader.bindPattern (read : Reader) (u : Frontend.Unit) (bs : Prefix)
    (ty : Tree) (actual : Option Supplied) : Option (Option Prefix) := do
  let hs ← patterns ty
  if hs.isEmpty then return some bs
  let v ← actual
  let src ← v.witness
  let mut bound := bs
  for h in hs do
    if missingUnder read.layouts h.path src false then return none
    bound ← bound.unify u read.layouts v h
  for h in hs do
    if let some spec := child h.binder "specialization" then
      let entry ← bound.findName (header h.binder).name
      let want ← (← read.atPrefix bound spec).ground
      if !(← matchesConstraint read.layouts v h (← entry.meaning.ground) want) then return none
  return some bound

-- Both constant forms are available to subsequent parameters but
-- occupy no runtime slot. Bind patterns before converting the supplied
-- constant, so $N:$T introduces T at the same point as an ordinary port.
def stageConstant (read : Reader) (u : Frontend.Unit) (x : Progress)
    (f n : Tree) (actual : Option Supplied) : Option (Option Progress) := do
  guard (!(details f).promoted && (← modifier u n) == .inferred &&
    ((header f).wire.roles.lookup "default").isNone)
  let t ← child f "type"
  let some bs ← read.bindPattern u x.bindings t actual | return none
  let (form,notes) ← read.read bs t
  let v ← actual
  let y := {x with
    cursor := x.cursor + 1, erased := x.erased ++ [x.cursor],
    notes := x.notes ++ notes}
  if let .procedure h := form then
    let ty := h.head.signature.key
    guard h.head.pureFn
    if v.conflict ty then return none
    guard (v.signature.isSome && v.matchesType ty)
    let b ← bs.add u n (.target h)
    let p : Field := ⟨(header n).name,site u n,ty,.inferred,none,some h,false⟩
    return some {y with bindings := b, constants := x.constants ++ [(x.cursor,p)]}
  let ty ← form.ground
  guard (ty == .native "string" || (Body.scalarAbi ty).isSome)
  match v with
  | .constant c =>
    if v.conflict ty then return none
    let saved ← ScalarInput.bind ty c
    let b ← bs.add u n (.exact (← ScalarInput.constant saved))
    return some {y with bindings := b, values := x.values ++ [(x.cursor,site u n,saved)]}
  | .value .. | .type .. | .elements .. | .predicate => return none
  | .contextual .. => none

-- The caller supplies a value or omits this slot, never both. The
-- literal's signature is in the definition environment, instantiated
-- by the preceding witnesses. Only omission demands the helper body.
def inlineField (read : Reader) (u : Frontend.Unit) (x : Progress) (bs : Prefix)
    (f lit : Tree) (omitted : Bool) : Option (Part × List Mention) := do
  let [n] ← group f "names" | none
  guard (!(details f).promoted && (← modifier u n) == .inferred)
  let sig ← child lit "type"
  let explicit ← (child f "type").mapM fun ty => do
    let (.procedure h,ns) ← read.read bs ty | none
    pure (h,ns)
  let mut inferred := bs
  if hasPoly sig then
    let (view,_) ← explicit
    let some extended ← read.bindPattern u bs sig (some (.value view.head.signature.key (some view))) | none
    inferred := extended
  let (.procedure helper,notes) ← read.read inferred sig | none
  let (port,extra) := explicit.getD (helper,[])
  let ty := port.head.signature.key
  guard (passes helper.head.signature ty)
  let p : Field := ⟨(header n).name,site u n,ty,.inferred,none,some port,false⟩
  let names := (identifiers sig).map fun n => (header n).name
  let used := inferred.filter fun b => names.contains b.entry.name
  let ts := Prefix.types used
  let vs := (x.values.map Prod.snd).filter fun v => used.any (·.entry.site == v.1)
  let spec : Specialization := ⟨ts.map (fun (e,t) => (e.site,t)),[],[],vs⟩
  let (fill,demands) ← chooseDefault omitted (site u lit) helper.head spec
  return (.fields [{p with fill}],extra ++ notes ++ demands)

def advance (read : Reader) (u : Frontend.Unit) (slots : List (Nat × Supplied))
    (x : Progress) (f : Tree) : Option (Option Progress) := do
  let ns ← group f "names"
  let actual := slots.lookup x.cursor
  if let [n] := ns then
    if (header n).kind == "PolyType" then
      if typeParameter f then
        if actual.any (fun a => match a with | .type .. => false | _ => true) then return none
        return ← stageType read u x f n actual
      return ← stageConstant read u x f n actual
  guard (ns.all (fun n => (header n).kind == "Ident"))
  let mut bs := x.bindings
  if let some ty := child f "type" then
    let some found ← read.bindPattern u bs ty actual | return none
    bs := found
  let (v,notes) ← match inlineLiteral f with
    | some lit => inlineField read u x bs f lit actual.isNone
    | none => read.read bs f
  let ps ← v.ports
  guard (ps.length == max ns.length 1)
  for (p,i) in ps.zipIdx do
    match slots.lookup (x.cursor + i) with
    | some v =>
      if !v.fitsPort p.type then
        guard (v.conflict p.type)
        return none
    | none => guard (p.fill.isSome || p.variadic)
    if let some n := ns[i]? then
      -- A directly inferred callback can use the selected declaration's
      -- defaults. An explicit callback type supplies its own interface.
      let inferred := (child f "type").any fun t => (header t).kind == "PolyType"
      let h := if inferred then (slots.lookup (x.cursor+i)).bind Supplied.signature else none
      bs ← valueBinding bs u p n h
  -- Carry the same interface used by later type defaults to the
  -- executable body, including through another inferred parameter.
  let ports := ps.map fun p => match (bs.findName p.name).map Bound.meaning with
    | some (.target h) => {p with callable := some h}
    | _ => p
  return some {x with
    bindings := bs, cursor := x.cursor + ps.length, inputs := x.inputs ++ ports,
    notes := x.notes ++ notes}

def extend (read : Reader) (u : Frontend.Unit) (slots : List (Nat × Supplied))
    (x : Progress) (f : Tree) : Option Progress :=
  (advance read u slots x f).join

-- Stop at the first failed field in declaration order. The inner
-- option records a definite mismatch, the outer one missing evidence.
def bindInputs (read : Reader) (u : Frontend.Unit) (slots : List (Nat × Supplied)) :
    List Tree → Progress → Option (Option Progress)
  | [], x => some (some x)
  | f::fs, x => do
    let some y ← advance read u slots x f | return none
    bindInputs read u slots fs y

theorem sameInputs (read : Reader) (u : Frontend.Unit) (slots : List (Nat × Supplied))
    (fs : List Tree) (x : Progress) :
    (bindInputs read u slots fs x).join = fs.foldlM (extend read u slots) x := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.foldlM_cons,extend,bindInputs]
    cases h : advance read u slots x f with
    | none => rfl
    | some y => cases y with
      | none => rfl
      | some y => exact ih y

def outputs (read : Reader) (bs : Prefix) (sig : Tree) : Option (List Field) := do
  if ((header sig).wire.roles.lookup "results").isSome then
    (← read.atPrefix bs (← child sig "results")).ports
  else some []

def resultFields (read : Reader) (bs : Prefix) (sig : Tree) :
    Option (List Field × List Mention) := do
  if ((header sig).wire.roles.lookup "results").isNone then return ([],[])
  let (v,notes) ← read.read bs (← child sig "results")
  return (← v.ports,notes)

-- Comma-separated where clauses stop at the first false predicate.
-- Keep an unresolved operand distinct from a false condition. Only
-- established types and constants are admissible here.
def conditions (read : Reader) (bs : Prefix) : List Tree → Option (Bool × List Mention)
  | [] => some (true,[])
  | t::ts => do
    let (v,notes) ← read.read bs t
    if !(← (← v.scalar).flag?) then return (false,notes)
    let (b,rest) ← conditions read bs ts
    return (b,notes ++ rest)

def satisfies (read : Reader) (bs : Prefix) (clauses : List Tree) :=
  (conditions read bs clauses).map Prod.fst

-- The result list uses the same prefix regardless of written argument
-- order. Return the full substitution alongside the retained interface.
def trial (read : Reader) (u : Frontend.Unit) (key : Site) (sig : Tree)
    (fs clauses : List Tree) (slots : List (Nat × Supplied)) : Option (Option Trial) := do
  guard (slots.map Prod.fst).Nodup
  let some x ← bindInputs read u slots fs {} | return none
  guard (slots.all (·.1 < x.cursor))
  let (rs,results) ← resultFields read x.bindings sig
  guard (rs.all fun r => r.name == "_" || (x.bindings.findName r.name).isNone)
  let (ok,requirements) ← conditions read x.bindings clauses
  let h@(.mk _ _ _ cb) ← prototype u sig x.inputs rs
  let d : Instance :=
    ⟨key,x.bindings.types,x.erased,x.constants,x.values,x.inputs,rs,cb,x.notes ++ results ++ requirements⟩
  return some ⟨ok,d,h.bindAt key⟩

def specialize (read : Reader) (u : Frontend.Unit) (key : Site) (sig : Tree)
    (fs clauses : List Tree) (slots : List (Nat × Supplied)) : Option Instance :=
  (trial read u key sig fs clauses slots).join.bind Trial.accept

-- Only a constraint at the parameter root is a native preference.
-- A nested constraint still needs checking. Parentheses are transparent.
def specializedRoot := fold fun t (xs : Parts Bool) =>
  if (header t).kind == "Paren" then xs.any Prod.snd
  else (header t).kind == "PolyType" && (child t "specialization").isSome

-- An ordinary default is formed at declaration, before specializing
-- value parameters. Recognize a direct reference through arithmetic
-- and grouping. Leave expressions needing another scope to the reader.
def dependsOnValue (names : List String) := fold fun t (xs : Parts Bool) =>
  match (header t).kind with
  | "Ident" => names.contains (header t).name
  | "Paren" | "Unary" | "Binary" => xs.any Prod.snd
  | _ => false

-- Type variables and parameter names share a scope. The result
-- list may refer to an existing witness but cannot supply a new
-- one. Keep just the identifier span for a redeclaration, even
-- when a binder carries an entire specialization after its name.
def binderFault (sig : Tree) : Option Tree := do
  let mut seen := []
  let mut values := []
  let inputs ← formals sig
  let outputs := (child sig "results").toList.flatMap children
  for (f,isResult) in inputs.map (·,false) ++ outputs.map (·,true) do
    let names ← group f "names"
    if !typeParameter f then
      if let some arg := child f "default" then
        if names.any (fun n => (header n).kind == "PolyType") || dependsOnValue values arg then
          return arg
      values := values ++ (names.map fun n => (header n).name).filter (· != "_")
    for n in names ++ (child f "type").toList.flatMap polymorphic do
      let h := header n
      if h.name == "_" then continue
      if seen.contains h.name || (isResult && h.kind == "PolyType") then
        if h.kind == "PolyType" then return ← (children n).head?
        return n
      seen := h.name :: seen
  none

def scheme (read : Reader) (u : Frontend.Unit) (key : Site) (sig : Tree) (clauses : List Tree) :
    Option Scheme := do
  let fs ← formals sig
  let groups ← fs.mapM fieldNames
  let flags := (fs.zip groups).flatMap fun (f,ns) =>
    List.replicate ns.length ((child f "type").any fun x => (header x).kind == "Ellipsis")
  let slot ← Rest.position flags
  guard (binderFault sig).isNone
  guard (defaultFault sig).isNone
  guard (inlineFault u sig).isNone
  let needed := (fs.zip groups).flatMap fun (f,ns) =>
    List.replicate ns.length ((header f).wire.roles.lookup "default").isNone
  let required := needed.zipIdx.filterMap fun (b,i) =>
    if b && slot != some i then some i else none
  -- A required type witness is positional. Preserve the binder and
  -- declaration checks above, but expose no label to the caller.
  -- A dependent default has a label for its explicit override.
  let labels := (fs.zip groups).flatMap fun (f,ns) =>
    if typeParameter f && ((header f).wire.roles.lookup "default").isNone
    then List.replicate ns.length "_" else ns
  let specialized := fs.any fun f => (child f "type").any specializedRoot
  let valuePorts := ((fs.zip groups).flatMap fun (f,ns) =>
    List.replicate ns.length (!typeParameter f &&
      (group f "names").any (fun ns => ns.any (fun n => (header n).kind == "PolyType")))).zipIdx
  return ⟨key,labels,slot,required,trial read u key sig fs clauses,specialized,
    valuePorts.filterMap (fun (isValue,i) => if isValue then some i else none)⟩

theorem binderRefused {sig n} (bad : binderFault sig = some n)
    (read : Reader) (u : Frontend.Unit) (key : Site) (clauses : List Tree) :
    scheme read u key sig clauses = none := by
  simp [scheme,bad,guard,bind,Option.bind_eq_none_iff]

theorem orderedInputs {read u key sig fs clauses slots d}
    (ok : specialize read u key sig fs clauses slots = some d) :
    d.declaration = key ∧ (slots.map Prod.fst).Nodup ∧ ∃ x,
      fs.foldlM (extend read u slots) ({} : Progress) = some x ∧
      satisfies read x.bindings clauses = some true ∧
      (∃ out inputs guards, resultFields read x.bindings sig = some (out,inputs) ∧
        conditions read x.bindings clauses = some (true,guards) ∧ d.notes = x.notes ++ inputs ++ guards) ∧
      d.inputs = x.inputs ∧ d.choices = x.bindings.types ∧ d.erased = x.erased ∧ d.constants = x.constants ∧
      d.values = x.values ∧
      ∀ pair ∈ slots, pair.1 < x.cursor := by
  obtain ⟨choice,formed,kept⟩ := Option.bind_eq_some_iff.mp ok
  have complete : trial read u key sig fs clauses slots = some (some choice) := by
    cases g : trial read u key sig fs clauses slots <;> simp [g] at formed
    exact congrArg some formed
  simp only [trial,bind,Option.bind_eq_some_iff,Option.pure_def] at complete
  obtain ⟨_,unique,_|x,found,next⟩ := complete
  · simp at next
  have ordered := sameInputs read u slots fs {}
  rw [found] at ordered
  simp only [Option.bind_eq_some_iff] at next
  obtain ⟨_,bound,⟨rs,results⟩,outputsOk,_,_,⟨b,req⟩,good,⟨_,_,_,cb⟩,_,last⟩ := next
  cases last
  cases b <;> simp [Trial.accept] at kept
  subst d
  exact ⟨rfl,by simpa [guard] using unique,x,ordered.symm,by simp [satisfies,good],
    ⟨rs,results,req,outputsOk,good,by simp⟩,rfl,rfl,rfl,rfl,rfl,
    by simpa [guard,List.all_eq_true] using bound⟩

end Production.Standard.General.Source.Raw.Types
