import P3GeneralSourceSwitchSource

namespace Production.Standard.General.Source.Raw.Operand
open ThorFrontParse (Tree)
open PartC (Site)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

def annotation (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (read : Site → Option Constant) (lookup : Types.Lookup) (t : Tree) (count : Nat) : Option Ground := do
  let localTy := Slot.localType s a u bs read lookup
  if (header t).kind == "ArrayType" then
    let len ← child t "len"
    if (header len).kind == "Unary" && (header len).op == "?" then
      return .fixed count (← localTy (← child t "elem"))
  localTy t

-- Named fields may write through several embeddings. Compose offsets
-- only after selecting each member in its own receiver. Keep source
-- order, including overlapping writes to a parent and a child.
def initializer (lookup : Types.Lookup) (ty : Ground) (path : Names.Using.Path) :
    Option (Ground × Calls.Field) := do
  let mut atTy := ty
  let mut offset := 0
  let mut last := none
  for step in path do
    -- A named initializer writes into the record being constructed.
    -- It cannot follow a pointer out of that record.
    guard (!step.indirect)
    let (col,some f) ← Types.stepAt lookup atTy step | none
    offset := offset + f.offset
    last := some {f with offset}
    atTy := col.type
  return (atTy,← last)

def construct (lookup : Types.Lookup) (u : Frontend.Unit) (t : Tree) (ty : Ground)
    (parts : List Tree) (ops : List Operand) : Option Operand := do
  let (key,row) ← Types.rowOf lookup ty
  let shape ← row.layout
  let paths ← if parts.any fun x => (header x).kind == "FieldValue" then do
      let ns ← parts.mapM fun x => do
        guard ((header x).kind == "FieldValue")
        let n ← child x "field"
        guard ((header n).kind == "Ident")
        return (header n).name
      guard ns.Nodup
      ns.mapM (Types.route lookup ty)
    else if parts.isEmpty then some []
    else do
      guard (parts.length == row.columns.length)
      pure (row.columns.map fun f => [Names.Using.Step.mk key (.inl f.pos) false])
  let fs ← paths.mapM (initializer lookup ty)
  return .series ⟨site u t,.construct ty shape fs,some ty⟩ (parts.map (site u)) ops

-- Both an explicit dereference and selection through a pointer read
-- the pointer once. Permission to rebind that pointer is independent.
def referent (lookup : Types.Lookup) (p root : Site) (ty : Ground) (base : Operand) :
    Option Operand := do
  let .pointer false t := ty | none
  let storage ← Types.representation lookup t
  return .series ⟨p,.deref t storage,some t⟩ [root] [base]

def fieldBase (lookup : Types.Lookup) (p root : Site) (ty : Ground) (base : Operand) :
    Option Operand :=
  if (Types.receiver ty).2 then referent lookup p root ty base else some base

theorem rootField {lookup p root ty base target}
    (ok : fieldBase lookup p root ty base = some target) : target.root? = base.root? := by
  unfold fieldBase at ok
  split at ok
  · unfold referent at ok
    split at ok
    · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      rfl
    · contradiction
  · cases ok
    rfl

-- Selecting a promoted field expands to ordinary direct selections.
-- There is exactly one occurrence of the receiver at the root.
def project (lookup : Types.Lookup) (p : Site) :
    Site → Operand → Names.Using.Path → Option Operand
  | _,base,[] => some base
  | root,base,step :: rest => do
    let ty ← base.known
    let (col,native) ← Types.stepAt lookup ty step
    let f ← native
    let obj ← fieldBase lookup p root ty base
    let select := Slot.Form.project (Types.receiver ty).1 col.type f
    project lookup p p (.series ⟨p,select,some col.type⟩ [root] [obj]) rest

theorem sameProjection {lookup p root base path result ty}
    (known : Operand.known base = some ty)
    (ok : project lookup p root base path = some result) :
    result.root? = base.root? ∧ result.known = Types.projectType lookup ty path := by
  induction path generalizing root base ty with
  | nil =>
    simp only [project,Option.some.injEq] at ok
    subst result
    exact ⟨rfl,known⟩
  | cons step rest ih =>
    obtain ⟨col,field,found⟩ : ∃ col field,
        Types.stepAt lookup ty step = some (col,some field) := by
      cases h : Types.stepAt lookup ty step with
      | none => simp [project,known,h] at ok
      | some pair =>
        rcases pair with ⟨col,_ | field⟩
        · simp [project,known,h] at ok
        · exact ⟨col,field,rfl⟩
    simp only [project,known,found,Bind.bind,Option.bind] at ok
    cases atBase : fieldBase lookup p root ty base with
    | none => simp [atBase] at ok
    | some obj =>
      rw [atBase] at ok
      have next := ih (ty := col.type) (root := p)
        (base := .series ⟨p,.project (Types.receiver ty).1 col.type field,some col.type⟩ [root] [obj]) rfl ok
      refine ⟨next.1.trans (rootField (target := obj) atBase),?_⟩
      rw [next.2]
      simp [Types.projectType,List.foldlM,found]

def literal (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (read : Site → Option Constant) (lookup : Types.Lookup) (t : Tree) (xs : Parts (Option Operand))
    (contextual : Option Ground := none) : Option Operand := do
  let span ← (header t).wire.roles.lookup "open"
  let start ← ThorFrontLex.decode (ThorIndexRoute.field u.file.raw span)
  guard (start == "[" || start == "{")
  let parts ← group t "elems"
  let ops ← named t xs "elems"
  let explicit ← if ((header t).wire.roles.lookup "type").isSome then do
      guard (start == "{")
      pure (some (← annotation s a u bs read lookup (← child t "type") ops.length))
    else pure none
  -- Only a brace literal without its own type can use the destination.
  -- Bracket literals continue to infer an array from their elements.
  if start == "{" then
    match explicit <|> contextual with
    | some ty@(.declared _) | some ty@(.aggregate "struct" _) =>
      return ← construct lookup u t ty parts ops
    | _ => pure ()
  if let some ty := explicit then
    let .fixed .. := ty | none
  guard (parts.all fun x => (header x).kind != "FieldValue")
  let hint := if start == "[" then do
      let [ty] ← (← ops.head?).inferred | none
      pure (Ground.fixed ops.length ty)
    else explicit
  return .series ⟨site u t,.literal (start == "[") explicit,hint⟩ (parts.map (site u)) ops

def endpoint (ix : Operand) : Option Slot.Endpoint := do
  let [idx] ← ix.inferred | none
  let known ← match ix.scalar with
    | none => some none
    | some x => do
      let (_,i) ← Scalars.integralValue (← x.asType idx)
      pure (some i)
  return ⟨idx,known⟩

def viewOp (p : Site) (kind : Slot.View) : Slot.Op :=
  ⟨p,.view kind,some kind.output⟩

-- Select only the visible prefix of a growing allocation. Subsequent
-- indexing, slicing, membership and iteration use ordinary slice rules.
def visible (p : Site) (x : Operand) :=
  if x.known == some Slot.ints then
    let b := Slot.Buffer.grow (.view false)
    Operand.series ⟨p,.buffer b,b.output⟩ [p] [x]
  else x

def subscript (u : Frontend.Unit) (t : Tree) (xs : Parts (Option Operand)) : Option Operand := do
  let base := visible (site u (← child t "expr")) (← role t xs "expr")
  let ix ← role t xs "index"
  let key ← endpoint ix
  let p := site u t
  let op ← match ← base.known with
    | .fixed n elem =>
      let kind := Slot.Form.element n elem key.type base.addressable key.constant
      some (Slot.Op.mk p kind (some elem))
    | .aggregate "soa[]" row =>
      some (Slot.Op.mk p (.rowAt row key) (some (Columns.element row)))
    | .slice elem => some (viewOp p (.item elem key))
    | _ => none
  return .series op [site u (← child t "expr"),site u (← child t "index")] [base,ix]

def view (u : Frontend.Unit) (t : Tree) (xs : Parts (Option Operand)) : Option Operand := do
  let base := visible (site u (← child t "expr")) (← role t xs "expr")
  let (count,elem) ← match ← base.known with
    | .fixed n e => do guard base.addressable; pure (some n,e)
    | .slice e => some (none,e)
    | _ => none
  let bound := fun (name : String) => do
    let some span := (header t).wire.roles.lookup name | return none
    let b ← (part xs span).join
    return some (← endpoint b,(path u,span),b)
  let lo ← bound "low"
  let hi ← bound "high"
  let v := Slot.View.range count elem (lo.map Prod.fst) (hi.map Prod.fst)
  let args := (lo.toList ++ hi.toList).map Prod.snd
  return .series (viewOp (site u t) v) (site u (← child t "expr")::args.map Prod.fst)
    (base::args.map Prod.snd)

def member (u : Frontend.Unit) (t : Tree) (x a : Operand) : Option Operand := do
  let a := visible (site u (← child t "right")) a
  let neg := (header t).op == "not_in"
  let p := site u t
  let op ← match ← a.known with
    | .fixed n elem => some (Slot.Op.mk p (.member n elem neg) (some ScalarOp.boolean))
    | .slice elem => some (viewOp p (.member elem neg))
    | _ => none
  return .series op [site u (← child t "left"),site u (← child t "right")] [x,a]

-- A native address argument here denotes a mutable dynamic-array
-- header. Resolve it by binder identity. No first-class raw address
-- or synthetic call to an unrelated user procedure is involved.
def growthCall (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (read : Site → Option Constant) (lookup : Types.Lookup) (t : Tree) (xs : Parts (Option Operand))
    (params : List (PartC.Callee × Ground)) (writable : List PartC.Callee) :
    Option (Slot.Op × List Site × List Operand) := do
  let .inl name ← binding s a u (← child t "callee") bs | none
  let first::rest ← group t "args" | none
  guard ((first::rest).all fun arg => (header arg).kind != "FieldValue")
  let more ← rest.mapM fun x => (part xs x.span).join
  let spread ← Rest.spread t
  let p := site u t
  let packet := fun (op : Slot.Buffer) (terms : List Tree) (values : List Operand) =>
    (Slot.Op.mk p (.buffer op) op.output,terms.map (site u),values)
  if name == "make" then
    guard (!spread && (← Slot.localType s a u bs read lookup first) == Slot.ints)
    return packet (.grow .make) rest more
  if ["cap","len","delete"].contains name then
    guard (!spread && rest.isEmpty)
    let arg ← (part xs first.span).join
    guard (arg.known == some Slot.ints)
    if name == "len" then
      return (viewOp p (.length (.native "int")),[site u first],[visible (site u first) arg])
    return packet (if name == "cap" then .grow .capacity else .freeDynamic) [first] [arg]
  guard ((header first).kind == "Unary" && (header first).op == "&")
  let x ← child first "expr"
  guard ((header x).kind == "Ident")
  let .inr entry ← binding s a u x bs | none
  let (k,ty) ← params.find? (·.1.1 == entry.site)
  guard (writable.contains k && ty == Slot.ints)
  let change ← match name,spread with
    | "append",v => some (Grow.Op.append v)
    | "resize",false => some .resize
    | "reserve",false => some .reserve
    | "pop",false => some .pop
    | "clear",false => some .clear
    | _,_ => none
  return packet (.grow change) (first::rest) (.input k ty :: more)

-- A constructor's type operand is resolved in the caller's lexical
-- scope. It is not a value argument. A shadowed name still uses the
-- ordinary procedure rule, including evaluation of every argument.
def bufferCall (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (read : Site → Option Constant) (lookup : Types.Lookup) (t : Tree) (xs : Parts (Option Operand)) :
    Option (Slot.Op × List Site × List Operand) := do
  let .inl name ← binding s a u (← child t "callee") bs | none
  guard (((header t).wire.roles.lookup "ellipsis").isNone)
  let raw ← group t "args"
  guard (raw.all fun arg => (header arg).kind != "FieldValue")
  let get := fun (x : Tree) => (part xs x.span).join
  let (op,terms) ← match name,raw with
    | "make",[target,count] => do
      let .slice elem ← Slot.localType s a u bs read lookup target | none
      let n ← get count
      let [idx] ← n.inferred | none
      pure (Slot.Buffer.make elem idx,[(site u count,n)])
    | "copy",[dst,src] => do
      let d ← get dst
      let .slice elem ← d.known | none
      pure (Slot.Buffer.copy elem,[(site u dst,d),(site u src,← get src)])
    | "delete",[arg] => do
      let v ← get arg
      if v.known == some (.native "string") then
        return (⟨site u t,.buffer .freeText,none⟩,[site u arg],[v])
      if let .input key ty := v then
        if let some k := numberKind ty then
          -- A local owns its header even if immutable. The outer
          -- procedure frame holds borrowed inputs, not local owners.
          guard (bs.dropLast.any fun frame => frame.earlier.any (·.site == key.1))
          return (⟨site u t,.buffer (.destroyNumber k),none⟩,[site u arg],[v])
      let .slice elem ← v.known | none
      pure (Slot.Buffer.release elem,[(site u arg,v)])
    | _,_ => none
  return (⟨site u t,.buffer op,op.output⟩,terms.map Prod.fst,terms.map Prod.snd)

-- Resolve even an unevaluated argument. A user-defined len takes the
-- ordinary call path, so its effects and those of its arguments remain.
def columnAt (p root : Site) (x : Operand) (row : Columns.Row) (i : Nat) : Option Operand := do
  let (_,elem) ← row[i]?
  return .series ⟨p,.column row i,some (.slice elem)⟩ [root] [x]

-- Direct field selection through a row index denotes a place in
-- just that column. Preserve the subscript's own bounds policy and
-- evaluate both base and index once. A bound row is already a copy.
def rowMember (p root : Site) (x : Operand) (row : Columns.Row) (i : Nat) : Option Operand := do
  let (_,elem) ← row[i]?
  if let .series ⟨atIndex,.rowAt _ key,_⟩ [src,atKey] [base,ix] := x then
    let col ← columnAt p src base row i
    return .series (viewOp atIndex (.item elem key)) [p,atKey] [col,ix]
  return .series ⟨p,.rowField row i,some elem⟩ [root] [x]

def columnLength (p root : Site) (x : Operand) (row : Columns.Row) : Option (Slot.Op × Operand) := do
  let (_,elem) ← row.head?
  return (viewOp p (.length elem),← columnAt root root x row 0)

-- An inferred row follows written order. Retain the actual argument
-- expressions (not their field labels) as the evaluation sites.
def columnCall (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (t : Tree) (args : List Operand) :
    Option (Slot.Op × List Site × List Operand) := do
  guard (!(← Rest.spread t))
  let actuals ← group t "args"
  guard (actuals.length == args.length)
  match ← nativeAt s a u bs (← child t "callee") with
  | "soa_zip" =>
    let parts ← (actuals.zip args).mapM fun (raw,x) => do
      let (p,arg) ← Direct.argument u raw 1
      let .slice elem ← x.known | none
      let rep ← Slot.inlineType elem
      guard (rep.size > 0)
      return (p,arg.label,elem)
    let fields ← Services.Zip.bind none (parts.map Prod.snd)
    return (⟨site u t,.columns fields,some (Columns.type fields)⟩,parts.map Prod.fst,args)
  | "len" =>
    let [x] := args | none
    let [arg] := actuals | none
    guard ((header arg).kind != "FieldValue")
    let .aggregate "soa[]" row ← x.known | none
    let p := site u arg
    let (op,first) ← columnLength (site u t) p x row
    return (op,[p],[first])
  | _ => none

def lengthOf (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (t : Tree) (args : List Operand) : Option Slot.Op := do
  let [x] := args | none
  guard (!(← Rest.spread t))
  let .inl "len" ← binding s a u (← child t "callee") bs | none
  let [arg] ← group t "args" | none
  guard ((header arg).kind != "FieldValue")
  match ← x.known with
  | .native "string" => return ⟨site u t,.bytes,some (.native "int")⟩
  | .fixed n elem => return ⟨site u t,.length n elem,some (.native "int")⟩
  | .slice elem => return viewOp (site u t) (.length elem)
  | _ => none

end Production.Standard.General.Source.Raw.Operand
