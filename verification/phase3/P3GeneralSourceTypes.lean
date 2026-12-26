import P3GeneralSourceFormation

namespace Production.Standard.General.Source.Raw.Types
open PartC (Site)
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

-- Type formation validates the selector without evaluating it. A
-- known fixed bound is a static obligation. For negative constants
-- require the bounds policy of the actual source file and command.
def indexElement (base ix : Part) (native : Option Bool) :
    Option (Except Unit Ground) := do
  let (extent,elem) ← match ← base.known with
    | .fixed n e => some (some n,e)
    | .slice e | .dynamic e => some (none,e)
    | _ => none
  let ty ← ix.scalar.map Constant.defaultType <|> ix.known
  if !(Resolved.Core.Scalars.integralType (← Body.reprOf ty)) then return .error ()
  if let some v := ix.scalar then
    let (_,k) ← Resolved.Core.Scalars.integralValue (← v.asType ty)
    if let some n := extent then
      if k < -(n : Int) || k ≥ n then return .error ()
      if k < 0 then
        if ← native then return .error ()
        guard (0 ≤ Calls.position n k ∧ Calls.position n k < n)
  return .ok elem

def indexed (u : Frontend.Unit) (t : Tree) (xs : Children) (native : Option Bool) :
    Option Part := do
  let base ← role t xs "expr"
  let .ok elem ← indexElement base (← role t xs "index") native | none
  if let .tableValue _ h := base then
    guard (h.head.signature.key == elem)
    -- The occurrence denotes a slot, never a procedure declaration.
    return .target (h.bindAt (site u t))
  return .value elem

-- Indexing changes the identity of the callable value. It cannot
-- change its interface or select the initializer's parameter names.
theorem indexedSlot {u : Frontend.Unit} {t xs native ty h ix}
    (base : role t xs "expr" = some (Part.tableValue ty h))
    (key : role t xs "index" = some ix)
    (valid : indexElement (.tableValue ty h) ix native = some (.ok h.head.signature.key)) :
    indexed u t xs native = some (.target (h.bindAt (site u t))) := by
  simp [indexed,base,key,valid,guard]

theorem indexedParameter {u : Frontend.Unit} {t xs native ix} {p : Field}
    {h : Prototype} {original} (declared : p.callable = some h)
    (table : tableElement p.type = some h.head.signature.key)
    (base : role t xs "expr" = some (parameterView p original))
    (key : role t xs "index" = some ix)
    (valid : indexElement (parameterView p original) ix native = some (.ok h.head.signature.key)) :
    indexed u t xs native = some (.target (h.bindAt (site u t))) := by
  rw [(parameterTable original declared table).1] at base valid
  exact indexedSlot base key valid

theorem indexMismatch {u : Frontend.Unit} {t xs native x ix}
    (base : role t xs "expr" = some x)
    (key : role t xs "index" = some ix)
    (bad : indexElement x ix native = some (.error ())) :
    indexed u t xs native = none := by
  simp [indexed,base,key,bad]

def sequenceType (make : Ground → Ground) (element : Part) : Option Part := do
  let ty := make (← element.ground)
  if let .procedure h := element then return .tableType ty h
  return .type ty

-- The synthetic set callee has zero width. A user procedure with
-- the same spelling isn't a set constructor.
def setElement (t : Tree) (xs : Children) : Option Ground := do
  let f ← child t "callee"
  guard ((header f).name == "__thor_set_type" && f.span.1 == f.span.2)
  let [element] ← named t xs "args" | none
  element.ground

-- Checking a directive within a type is separate from requesting a
-- result. The inner application must already have a signature. Only
-- a statically selected provider can be the subject of #run.
def fixedProvider (s : Universe) (a : Catalog.Answers) (p : Part) : Bool :=
  let direct := fun k => ((declared s a k).bind Decl.routine).isSome
  match p with
  | .target h => direct h.head.key.1
  | .generic g => direct g.key
  | .family hs => hs.all fun h => direct h.head.key.1
  | .mixed hs => hs.all fun h => direct (memberSite h)
  | _ => false

-- A prior explicit request can supply an input to an outer request.
-- It has been checked by the child rule. Do not evaluate either here.
def staticInput (scalar : Tree → Option Constant) (node : Tree) : Bool :=
  let actual := if (header node).kind == "FieldValue" then child node "value" else some node
  (actual.bind ungroup).any fun x => Operand.marker x == some true || (scalar x).isSome

def directive (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (lookup : Lookup) (values : Site → Option Constant)
    (t : Tree) (xs : Children) (force : Bool) : Option Part := do
  guard ((header t).kind == "Call")
  let [arg] ← named t xs "args" | none
  if force then
    let [call] ← group t "args" | none
    guard ((header call).kind == "Call" && (Operand.marker call).isNone)
    let .applied [_] _ := arg | none
    let .inr e ← binding s a u (← child call "callee") bs | none
    let provider ← lookup e.site
    guard (fixedProvider s a (Scope.actual bs e.site provider))
    guard ((← group call "args").all (staticInput (scalarIn bs s a a u values)))
    return arg
  -- #runtime suppresses a value, never its declared type. Avoid
  -- supplying a compile-time argument to an enclosing overload.
  match arg with
  | .exact x => return .value x.defaultType
  | .applied .. | .value .. | .tableValue .. | .target .. | .predicate => return arg
  | _ => none

-- A query may be nested at any type position. In a lexical scope
-- runtime inputs contribute their types, never their contents.
-- Reject ambiguous dependencies on the enclosing local environment.
-- In particular an enclosing variable must not turn into a homonymous
-- global when the literal body is checked in its own file frame.
def detached (u : Frontend.Unit) (bs : Frames) (t : Tree) : Bool := Id.run do
  let outer := bs.flatMap fun b => (b.earlier ++ b.constants).map (·.name)
  if outer.isEmpty then return true
  let some own := procedureFrame u t | return false
  let some sig := child t "type" | return false
  let some body := child t "body" | return false
  let independent := fun (arg : Bool) => fold (α := Bool) (fun x cs =>
    (!["Ident","PolyType"].contains (header x).kind || !outer.contains (header x).name ||
      own.earlier.any (fun n => if arg then n.site == site u x else n.name == (header x).name)) &&
      cs.all Prod.snd)
  return independent true sig && independent false body

def readPart (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (lookup : Lookup) (values : Site → Option Constant) (t : Tree) (xs : Children)
    (native : Option Bool := none) : Option Part := do
  match (header t).kind with
  | "Index" => indexed u t xs native
  | "Ident" | "Selector" =>
    if let some root := role t xs "expr" then
      if root.known == some (numericType .rational) then
        let op ← ScalarOp.part (site u t) (← numericField t)
        if let some x := root.scalar then return .exact (← Constant.apply op [x])
        return .value op.output
      if root.known.isSome then return ← projection lookup t root
    match ← binding s a u t bs with
    | .inl "nil" => return .contextual fun t => match t with | .callable .. => true | _ => false
    | .inl "true" => return .exact (.literal (.flag true))
    | .inl "false" => return .exact (.literal (.flag false))
    | .inl name =>
      if let some k := Numbers.Kind.read name then
        guard (ThorFrontParse.thorMode u.file.name false)
        return .type (numericType k)
      return .type (← primitive name)
    | .inr e =>
      if intrinsic s e then return .query
      if let some x := values e.site then return .exact x
      match ← lookup e.site with
      | .promoted select => return .value (← select e.name).type
      | x => return Scope.actual bs e.site x
  | "TypeidType" =>
    guard (children t).isEmpty
    return .type (.native "typeid")
  | "PolyType" =>
    -- A $-binder is a witness site, not an ordinary file lookup.
    -- A nested callback introduces its own value ports. Type
    -- witnesses remain in the surrounding specialization frame.
    let e ← bs.findSome? fun b => b.earlier.find? (·.name == (header t).name)
    let p ← lookup e.site
    guard (p.ground.isSome)
    -- The substitution discharges conformance. The constraint itself
    -- must also be a type in a symbolic (possibly unused) header.
    if ((header t).wire.roles.lookup "specialization").isSome then
      let _ ← arg t xs "specialization"
    return p
  | "Deref" => do
    let .pointer false ty ← (← role t xs "expr").known | none
    return .value ty
  | "Compound" => compound u lookup t xs
  | "FieldValue" => role t xs "value"
  | "Literal" | "Unary" | "Binary" | "Ternary" | "WhenExpr" =>
    if (header t).kind == "Unary" && (header t).op == "**" then
      return ← spread lookup (← role t xs "expr")
    if (header t).kind == "Binary" then
      let l ← role t xs "left"
      let r ← role t xs "right"
      let op := (header t).op
      if ["in","not_in"].contains op then
        let yes ← membership l r
        return .exact (.literal (.flag (if op == "in" then yes else !yes)))
      if ["==","!="].contains op && l.ground.isSome then
        let eq := (← l.ground) == (← r.ground)
        return .exact (.literal (.flag (if op == "==" then eq else !eq)))
    let parts := xs.map fun (x,y) => (x,y.bind Part.scalar)
    if let some value := constantIn bs s a a u values t parts then return .exact value
    if (header t).kind == "WhenExpr" then
      let b ← (← (← role t xs "cond").scalar).flag?
      return ← role t xs (if b then "x" else "y")
    operation u t xs
  | "Paren" => role t xs "expr"
  | "PointerType" | "MultiPointerType" =>
    return .type (.pointer ((header t).kind == "MultiPointerType") (← arg t xs "elem"))
  | "Ellipsis" => return .type (.slice (← arg t xs "expr"))
  | "ArrayType" =>
    let elem ← role t xs "elem"
    if ((header t).wire.roles.lookup "len").isNone then return ← sequenceType .slice elem
    let n ← (← scalarIn bs s a a u values (← child t "len")).integer?
    guard (0 ≤ n)
    sequenceType (.fixed n.toNat) elem
  | "DynamicArrayType" =>
    let elem ← arg t xs "elem"
    if ((header t).wire.roles.lookup "capacity").isNone then
      return ← sequenceType .dynamic (← role t xs "elem")
    let n ← (← scalarIn bs s a a u values (← child t "capacity")).integer?
    guard (0 ≤ n)
    return .type (bounded n.toNat elem)
  | "MapType" => return .type (.map (← arg t xs "key") (← arg t xs "value"))
  | "Call" =>
    if let some force := Operand.marker t then
      return ← directive s a u bs lookup values t xs force
    if let some elem := setElement t xs then return .type (.set elem)
    let f ← role t xs "callee"
    let args ← named t xs "args"
    if let some k := f.ground.bind numberKind then
      let (_,swap) ← numericArguments t
      let op ← ScalarOp.construct (site u t) k (args.map Part.known) swap
      guard (fits args (op.inputs.map fun ty => [ty]))
      if let some v ← evaluateNumeric op (args.map Part.scalar) then return .exact v
      return .value op.output
    if let some dst := f.ground then
      let _ ← castArgument t
      let [arg] := args | none
      if let some x := arg.scalar then return .exact (← x.convert dst)
      let (op,_) ← conversion (site u t) (← arg.known) dst
      return .value op.output
    applyAt u t f args
  | "Field" =>
    if let some (.target provider) := role t xs "default" then
      let [n] ← group t "names" | none
      guard ((← modifier u n) == .inferred && !(details t).promoted)
      let view ← if (child t "type").isSome then do
          let .procedure h ← role t xs "type" | none
          pure h
        else some provider
      let ty := view.head.signature.key
      guard (passes provider.head.signature ty)
      return .fields [⟨(header n).name,site u n,ty,.inferred,
        some (.callback (some provider.head.key)),some view,false⟩]
    field (scalarIn bs s a a u values) u t xs
  | "Fields" =>
    let sections ← xs.mapM fun (_,v) => do (← v).ports
    return .fields sections.flatten
  | "Procedure" =>
    let d ← declared s a (site u t)
    guard ((header d.binder.declaration).kind == "Procedure" && detached u bs t)
    guard (← group t "where").isEmpty
    let .procedure h ← role t xs "type" | none
    return .target (h.bindAt (site u t))
  | "ProcedureType" => procedure u t xs
  | "ProcedureGroup" => Family.assemble (← named t xs "args")
  | _ => none

-- Even if no element is read at runtime, the initializer mentions
-- its providers. Recover every written position, not just the one a
-- constant index would select, and delegate to normal port checking.
def tableUses (s : Universe) (u : Frontend.Unit) (t : Tree) (xs : Children) (h : Prototype) :
    Option (List Mention) := do
  let elem := h.head.signature.key
  let groups ← (← group t "elems").mapM fun node => do
    let x ← (part xs node.span).join
    let v ← match x with
      | .family hs => do pure (Part.target (← Family.atType hs elem))
      | v => some v
    argumentAt s u node (site u node) v [elem]
  return groups.flatten

-- In a declaration a query may leave an obligation for body checking.
-- Ordinary type lookups have no such consumer. They can use the same
-- answer only if it needs no new promise from a provider.
def formationStep (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (values : Site → Option Constant) (outer : Scope) (t : Tree) (xs : Children)
    (native : Option Bool := none) :=
  if let some force := Operand.marker t then
    (directive s a u outer.frames outer.lookup values t xs force,[])
  else match witnessed s a u t xs with
  | none =>
    -- A shape from applyAt alone cannot stand for a checked call.
    -- Even a monomorphic callback can require a permission transfer.
    if (header t).kind == "Call" && (role t xs "callee").any (fun
      | Part.generic _ | Part.mixed _ | Part.family _ => true
      | v => v.selected.isSome) then (none,[])
    else
      let result := readPart s a u outer.frames outer.lookup values t xs native
      if (header t).kind == "Compound" then
        match result with
        | some (.tableValue _ h) =>
          match tableUses s u t xs h with
          | some notes => (result,notes)
          | none => (none,[])
        | _ => (result,[])
      else (result,[])
  | some (part,uses) => (some part,uses)

-- A type query may take the address of an existing mutable slot.
-- Require the same source binding, permission and representation as
-- for the corresponding value operand. A type alone is insufficient.
def addressType (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (place : Site → Option Ground) (outer : Scope) (t : Tree) (xs : Children) : Option Part := do
  let name ← child t "expr"
  guard ((header name).kind == "Ident")
  let .inr e ← binding s a u name outer.frames | none
  let ty ← place e.site
  let .value actual ← outer.lookup e.site | none
  guard (actual == ty)
  guard ((← role t xs "expr").known == some ty)
  let _ ← representation outer.lookup ty
  return .value (.pointer false ty)

theorem addressOrigin {s a u place outer t xs p}
    (ok : addressType s a u place outer t xs = some p) :
    ∃ name e ty, child t "expr" = some name ∧
      binding s a u name outer.frames = some (.inr e) ∧
      place e.site = some ty ∧ outer.lookup e.site = some (.value ty) ∧
      p = .value (.pointer false ty) := by
  unfold addressType at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨name,atName,_,_,target,source,next⟩ := ok
  cases target <;> try contradiction
  rename_i e
  simp only [Option.bind_eq_some_iff] at next
  obtain ⟨ty,granted,q,read,final⟩ := next
  cases q <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at final
  obtain ⟨_,eq,_,_,_,_,_,_,rfl⟩ := final
  simp [guard] at eq
  exact ⟨name,e,ty,atName,source,granted,by rw [read,eq],rfl⟩

def formationAt (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (lookup : Lookup) (values : Site → Option Constant) (t : Tree)
    (place : Site → Option Ground) (native : Option Bool := none) :=
  inScope u (fun outer node xs =>
    if (header node).kind == "Unary" && (header node).op == "&" then
      (addressType s a u place outer node xs,[])
    else formationStep s a u values outer node xs native) ⟨bs,lookup,false⟩ t

def formation (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (lookup : Lookup) (values : Site → Option Constant) (t : Tree) :=
  formationAt s a u bs lookup values t (fun _ => none)

def readScoped (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (lookup : Lookup) (values : Site → Option Constant) (t : Tree) : Option Part := do
  let r := formation s a u bs lookup values t
  guard (r.evidence.all fun m => m.transfers.isEmpty)
  r.value

-- Follow distinct declarations only while testing a specialization.
-- Resolve each underlying name in its declaring file. The ordinary
-- typed variable, result and instance key retain the outer identity.
def baseTypes (s : Universe) (a : Catalog.Answers) (lookup : Lookup)
    (values : Site → Option Constant) : Layouts := fun key => do
  guard key.2.isEmpty
  let follow := expand s a fun recur d => do
    match (header d.value).kind with
    | "DistinctType" =>
      let t ← child d.value "type"
      let ty ← (← readScoped s a d.unit [] lookup values t).ground
      match ty with
      | .declared (other,[]) => recur other
      | .declared _ => none
      | _ => return ty
    | "StructType" | "EnumType" | "UnionType" | "BitFieldType" =>
      guard ((header d.value).wire.roles.lookup "params").isNone
      return .declared (d.binder.entry.site,[])
    | _ => none
  follow (declarations s) key.1

-- Prefix bindings shadow the defining file, not the caller. Lexical
-- values remain abstract even if a particular actual was a literal.
def signatureReader (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (lookup : Lookup) (values : Site → Option Constant) (concrete := false) : Reader where
  lookup := lookup
  layouts := baseTypes s a lookup values
  read bs t := do
    let outer := Scope.mk [] lookup false
    -- Closed subexpressions such as an array length use the same
    -- declaration-site constants as ordinary signature expressions.
    let bound := fun p => match bs.find? (·.entry.site == p) with
      | some b => b.meaning.scalar
      | none => values p
    -- Default values must already be constant before specialization.
    -- The field's type (including any extent) is read in its children.
    let step := fun scope node =>
      formationStep s a u (if (header node).kind == "Field" then values else bound) scope node
    -- A list of named results continues the same prefix, introducing
    -- each whole group before the next. A single field sees only bs.
    let r := if (header t).kind == "Fields" then
        inScope u step outer t (some bs)
      else inScope u step (outer.extend bs) t
    -- Concrete signatures are reviewed at declaration. A generic
    -- signature is reviewed once its arguments determine the fields.
    return (← r.value,if concrete then [] else r.evidence)

-- A nominal identity needs no expansion of its layout. In particular
-- a record containing a pointer to itself has a finite reference.
-- Simple aliases, including aliases to procedure types, do expand.
def definition (s : Universe) (a : Catalog.Answers) (bs : Frames)
    (values : Site → Option Constant) (lookup : Lookup) (d : Decl) : Option Part := do
  guard (((header d.binder.declaration).wire.roles.lookup "type").isNone)
  let r := header d.value
  if ["StructType","EnumType","UnionType","DistinctType","BitFieldType"].contains r.kind then
    guard ((r.wire.roles.lookup "params").isNone)
    let key := (d.binder.entry.site,[])
    if r.kind == "StructType" then
      let fields := fun _ : Unit =>
        let nested := fun k => if k == key.1 then some (Part.type (.declared key)) else lookup k
        recordFields d.unit d.binder.entry.name key nested (readScoped s a d.unit bs nested values) d.value
      return .record key fields
    return .type (.declared key)
  let read := fun t => (formation s a d.unit bs lookup values t).value
  if let some (sig,_) := d.routine then
    guard bs.isEmpty
    let clauses ← group d.value "where"
    if hasPoly sig then
      let reader := signatureReader s a d.unit lookup values
      return .generic (← scheme reader d.unit d.binder.entry.site sig clauses)
    guard clauses.isEmpty
    let .procedure h ← read sig | none
    return .target (h.bindAt d.binder.entry.site)
  let v ← read d.value
  match v with
  | .target .. | .generic .. | .query | .family .. | .mixed .. => return v
  | _ => guard v.ground.isSome; return v

def definitions (s : Universe) (a : Catalog.Answers) :=
  expand s a (definition s a [] (constants s a a)) (declarations s)

def types (s : Universe) (a : Catalog.Answers) (key : Site) :=
  (definitions s a key).bind Part.ground

-- Header extraction precedes body checking. A header is a candidate,
-- never evidence that its body, effects, or implementation are valid.
def describe (s : Universe) (a : Catalog.Answers) (key : Site) :
    Option (Linking.Head Ground × List (Site × Resolved.Core.Item)) := do
  let d ← declared s a key
  let (sig,_) ← d.routine
  guard (inlineParent s a d).isNone
  guard (← group d.value "where").isEmpty
  let .procedure (.mk h defaults ..) ← (formation s a d.unit [] (definitions s a) (constants s a a) sig).value | none
  return ({ h with key := (key,[]) },defaults)

def signature (s : Universe) (a : Catalog.Answers) (key : Site) :=
  (describe s a key).map Prod.fst

-- On a failed concrete signature, re-use the normal field reading to
-- distinguish a known non-slice from an unresolved type. Descend only
-- through procedure inputs, including nested callback signatures. A
-- generic signature needs its own substitution before this question.
def inputFault (s : Universe) (a : Catalog.Answers) (key : Site) : Option (Site × Site) := do
  guard (signature s a key).isNone
  let d ← declared s a key
  let (sig,_) ← d.routine
  guard (!hasPoly sig)
  let u := d.unit
  let values := constants s a a
  let inputs := fold (α := List ThorIndexRoute.Span) (fun t xs =>
    match (header t).kind with
    | "ProcedureType" => ((child t "params").toList.flatMap children).map (·.span) ++ xs.flatMap Prod.snd
    | _ => xs.flatMap Prod.snd) sig
  let answer := inScope (α := Site × Site) u (fun outer f xs =>
    let scalar := scalarIn outer.frames s a a u values
    let usual := readPart s a u outer.frames outer.lookup values f xs
    let defect := do
      guard ((header f).kind == "Field" && inputs.contains f.span)
      let fs ← parametersAt scalar u f xs
      let bad ← fs.find? badAccess
      let ty ← child f "type" <|> child f "default"
      return (bad.pos,site u ty)
    (usual,defect.toList)) ⟨[],definitions s a,false⟩ sig
  answer.evidence.head?

theorem inputRefused {s a key p} (h : inputFault s a key = some p) :
    signature s a key = none := by
  unfold inputFault at h
  cases e : signature s a key with
  | none => rfl
  | some _ => rw [e] at h; contradiction

theorem sourceHead {s a key h} (hit : signature s a key = some h) :
    h.key = (key,[]) ∧ ∃ d t body, declared s a key = some d ∧ d.routine = some (t,body) ∧
      d.binder.entry.site = key := by
  obtain ⟨⟨_,_⟩,read,rfl⟩ := Option.map_eq_some_iff.mp hit
  simp only [describe,bind,Option.bind_eq_some_iff] at read
  obtain ⟨d,found,⟨sig,body⟩,routine,_,_,_,_,_,_,part,_,hit⟩ := read
  cases part <;> try contradiction
  case procedure =>
    rename_i proto _
    cases proto
    cases hit
    exact ⟨rfl,d,sig,body,found,routine,(ownSlot found).1⟩

end Production.Standard.General.Source.Raw.Types
