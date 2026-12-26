import P3GeneralSourceMembers

namespace Production.Standard.General.Source.Raw.Types
open PartC (Site)
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

-- Contextual braces are checked when their enclosing element or
-- parameter has a type. Never infer the shape from the element count.
def initializeFields (lookup : Lookup) (labels : List (Option String)) (xs : List Part)
    (ty : Ground) : Option Unit := do
  guard (labels.length == xs.length)
  match ty with
  | .native key =>
    -- Empty witnesses for scalar specializations have a type and
    -- contribute no runtime value, even when their actual is a call.
    guard (xs.isEmpty && key != "typeid" && key != "any")
  | .slice elem | .dynamic elem | .fixed _ elem =>
    if let .fixed n _ := ty then guard (xs.isEmpty || n == xs.length)
    guard (labels.all Option.isNone && xs.all (·.accepts [elem]))
  | _ =>
    let fs ← members lookup ty
    if xs.isEmpty then return ()
    if labels.all Option.isNone then
      guard (fits xs (fs.map fun f => [f.2]))
    else
      let ns ← labels.mapM id
      guard ns.Nodup
      for (n,x) in ns.zip xs do guard (x.accepts [← memberType lookup ty n])

def compound (u : Frontend.Unit) (lookup : Lookup) (t : Tree) (xs : Children) :
    Option Part := do
  let span ← (header t).wire.roles.lookup "open"
  let start ← ThorFrontLex.decode (ThorIndexRoute.field u.file.raw span)
  if start == "[" then
    guard (((header t).wire.roles.lookup "type").isNone &&
      (← group t "elems").all fun x => (header x).kind != "FieldValue")
    let values ← named t xs "elems"
    if let some ts := values.mapM Part.ground then return .typeList ts
    return .numbers (← values.mapM fun x => do (← x.scalar).integer?)
  guard (start == "{")
  let labels ← (← group t "elems").mapM fun e => do
    if (header e).kind != "FieldValue" then return none
    let n ← child e "field"
    guard ((header n).kind == "Ident")
    return some (header n).name
  let check := initializeFields lookup labels (← named t xs "elems")
  if ((header t).wire.roles.lookup "type").isNone then
    return .contextual (fun ty => (check ty).isSome)
  let declared ← role t xs "type"
  let ty ← declared.ground
  check ty
  if let .tableType _ h := declared then return .tableValue ty h
  return .value ty

def projection (lookup : Lookup) (t : Tree) (x : Part) : Option Part := do
  let n ← child t "field"
  guard ((header t).op == "." && (header n).kind == "Ident")
  return .value (← memberType lookup (← x.known) (header n).name)

-- Expansion is a pack, not a call. Fixed arrays contribute one port
-- per element in increasing index order, records one per declared field.
-- Runtime lengths cannot determine a static arity.
def expansion (lookup : Lookup) : Ground → Option (List Ground)
  | .fixed n t => some (List.replicate n t)
  | t => (members lookup t).map (·.map Prod.snd)

def spread (lookup : Lookup) (x : Part) : Option Part := do
  let ts ← expansion lookup (← x.known)
  return .expanded ts

theorem spreadOrder {lookup x p} (ok : spread lookup x = some p) :
    ∃ t ts, x.known = some t ∧ expansion lookup t = some ts ∧
      p = .expanded ts ∧ inspect [p] = none := by
  simp only [spread,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨t,got,ts,checked,rfl⟩ := ok
  exact ⟨t,ts,got,checked,rfl,rfl⟩

theorem spreadArray {x : Part} {n elem} (lookup : Lookup)
    (ty : x.known = some (.fixed n elem)) :
    spread lookup x = some (.expanded (List.replicate n elem)) := by
  simp [spread,ty,expansion]

theorem spreadRecord {x : Part} {t lookup fields}
    (ty : x.known = some t) (fs : members lookup t = some fields) :
    spread lookup x = some (.expanded (fields.map Prod.snd)) := by
  have meaning : expansion lookup t = some (fields.map Prod.snd) := by
    cases t <;> first | exact congrArg (Option.map (List.map Prod.snd)) fs | contradiction
  simp [spread,ty,meaning]

-- Membership uses precisely the resolved type identities. In
-- particular a distinct type cannot match its representation.
def membership (x : Part) : Part → Option Bool
  | .typeList [] => do
    guard (x.ground.isSome || (x.scalar.bind Constant.integer?).isSome)
    return false
  | .typeList ts => do return ts.contains (← x.ground)
  | .numbers ns => do return ns.contains (← (← x.scalar).integer?)
  | _ => none

theorem typeMembership {x t ts b} (known : Part.ground x = some t)
    (ok : membership x (.typeList ts) = some b) : b = true ↔ t ∈ ts := by
  cases ts with
  | nil =>
    simp [membership,known,guard,bind] at ok
    simp [← ok]
  | cons y ys =>
    simp [membership,known] at ok
    simp [← ok]

end Production.Standard.General.Source.Raw.Types
