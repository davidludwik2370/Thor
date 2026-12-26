import P3GeneralSourceProbes
import P3GeneralFoldInference

namespace Production.Standard.General.Source.Raw.Types
open PartC (Site)
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

-- A type pattern is read twice with different jobs. The paths below
-- identify witnesses. The ordinary type rules then check the entire
-- substituted type, including every constructor and repeated use.
structure Hole where
  binder : Tree
  path : List Inference.Part

def hasPoly (t : Tree) := !(polymorphic t).isEmpty

def projectFields (step : Nat → Inference.Part) (fs : Tree) (hs : List Hole) :
    Option (List Hole) := do
  let mut offset := 0
  let mut out := []
  for f in children fs do
    let names ← group f "names"
    let width := max 1 names.length
    let here := hs.filter fun h =>
      f.span.1 ≤ h.binder.span.1 && h.binder.span.2 ≤ f.span.2
    -- A grouped field shares its type. The final signature check also
    -- checks the other ports of the group against that type.
    out := out ++ (here.map fun h => {h with path := step offset :: h.path})
    offset := offset + width
  guard (out.length == hs.length)
  return out

def patterns := fold fun t (xs : Parts (Option (List Hole))) => do
  let prior := (← xs.mapM Prod.snd).flatten
  let under := fun (name : String) (step : Inference.Part) => do
    let hs ← role t xs name
    return hs.map (fun h => {h with path := step :: h.path})
  if (header t).kind == "PolyType" then
    let name::tail := children t | none
    guard ((header name).kind == "Ident" && (header name).name == (header t).name)
    let own : Hole := ⟨t,[]⟩
    if ((header t).wire.roles.lookup "specialization").isNone then
      guard (tail.isEmpty && prior.isEmpty)
      return [own]
    -- Keep the actual type for the outer witness. Only the pattern
    -- to the right of '/' looks through a distinct declaration.
    let [constraint] := tail | none
    guard (constraint.span == (← child t "specialization").span)
    let nested ← under "specialization" .representation
    guard (nested.length == prior.length)
    return own :: nested
  if prior.isEmpty then return []
  let paths ← match (header t).kind with
    | "Field" | "Fields" | "Paren" => some prior
    | "ArrayType" => under "elem" (if (child t "len").isSome then .array else .slice)
    | "Ellipsis" => under "expr" .slice
    | "DynamicArrayType" => do
      if ((header t).wire.roles.lookup "capacity").isNone then return ← under "elem" .dynamic
      -- A fixed-capacity list stores the elements in its inline array.
      -- Matching the entire substituted type still checks the capacity.
      return (← under "elem" .array).map (fun h => {h with path := .member 1 :: h.path})
    | "MapType" => do return (← under "key" .domain) ++ (← under "value" .range)
    | "PointerType" | "MultiPointerType" => under "elem" .pointer
    | "ProcedureType" => do
      let ins ← projectFields .argument (← child t "params") (← role t xs "params")
      if ((header t).wire.roles.lookup "results").isNone then return ins
      return ins ++ (← projectFields .result (← child t "results") (← role t xs "results"))
    | _ => none
  guard (paths.length == prior.length)
  return paths

-- A missing projection only rules out a member if a known type
-- constructor prevents the required path. A nominal representation
-- or a possible promotion leaves the path open. No layout oracle is
-- needed to discard an impossible path.
private def obstructs : Ground → Bool
  | .declared .. | .aggregate .. | .set ..
  | .pointer _ (.declared _) | .pointer _ (.aggregate ..) => false
  | .native s => s != "any" && s != "rawptr"
  | _ => true

-- A specialization first asks for the actual base type. Before
-- that step a declaration may require a layout to reveal its shape.
-- In particular, failing to resolve a base never rules out a member.
def missingUnder (layouts : Layouts) : List Inference.Part → Ground → Bool → Bool
  | [], _, _ => false
  | step :: rest, ty, exposed =>
    match Inference.projectPart layouts step ty with
    | some inner => missingUnder layouts rest inner (match step with
      | .representation => true | _ => false)
    | none => match step with
      | .representation => false
      | _ => obstructs ty || (exposed && match ty with
        | .declared _ => true | _ => false)

def lacksPath (path : List Inference.Part) (ty : Ground) :=
  missingUnder (fun _ => none) path ty false

-- Missing evidence stays open. Once enough layout information has
-- been obtained for an exclusion, later declarations cannot undo it.
theorem missingUnderSound {path ty exposed} {known layouts : Layouts}
    (retain : ∀ k t, known k = some t → layouts k = some t)
    (no : missingUnder known path ty exposed) :
    Inference.projectType layouts path ty = none := by
  induction path generalizing ty exposed with
  | nil => contradiction
  | cons step rest ih =>
    rw [Inference.projectType]
    simp only [missingUnder] at no
    cases h : Inference.projectPart known step ty with
    | none =>
      rw [h] at no
      have eq : Inference.projectPart layouts step ty = none := by
        cases step <;> cases ty <;> first | exact h | contradiction
      rw [eq]; rfl
    | some inner =>
      have eq : Inference.projectPart layouts step ty = some inner := by
        cases step <;> cases ty <;> first | exact h | exact retain _ _ h
      rw [eq]
      rw [h] at no
      exact ih no

theorem projectionMissing {path ty} (no : lacksPath path ty) (layouts : Layouts) :
    Inference.projectType layouts path ty = none :=
  missingUnderSound (known := fun _ => none) (exposed := false)
    (fun _ _ h => by contradiction) no

def Supplied.signature : Supplied → Option Prototype
  | .type _ h | .value _ h => h
  | .predicate | .constant _ | .contextual .. | .elements .. => none

-- Resolve the type-level and value-level sides to distinct entries
-- even for a callback. The latter alone can be called in a query.
structure Bound where
  entry : Names.Entry
  meaning : Part

abbrev Prefix := List Bound

def Prefix.findName (bs : Prefix) (n : String) := bs.find? (·.entry.name == n)

def Prefix.add (bs : Prefix) (u : Frontend.Unit) (name : Tree) (p : Part) :
    Option Prefix := do
  let n := (header name).name
  guard (!n.isEmpty && n != "_" && (bs.findName n).isNone)
  let e : Names.Entry := ⟨n,site u name,.fileOnly,[]⟩
  return bs ++ [⟨e,p⟩]

-- Defaults belong to the callable declaration. A type variable
-- carries only its interface. Keep the original target separately
-- when forming the parameter's type-only binding.
def withoutDefaults : Prototype → Prototype
  | .mk h _ ps r => .mk h [] ps r

def Prefix.unify (bs : Prefix) (u : Frontend.Unit) (layouts : Layouts) (actual : Supplied) (h : Hole) :
    Option Prefix := do
  let ty ← Inference.projectType layouts h.path (← actual.witness)
  let sig := if h.path.isEmpty then actual.signature.map withoutDefaults else none
  if let some found := bs.findName (header h.binder).name then
    guard (found.meaning.ground == some ty)
    return bs
  bs.add u h.binder (viewed ty sig)

def Prefix.types (bs : Prefix) :=
  bs.filterMap fun b => b.meaning.ground.map (b.entry,·)

-- A value does not satisfy a type slot. An explicit choice does not
-- depend on a successful read of the omitted default.
def chooseType (supplied : Option Supplied) (fallback : Unit → Option Part) :
    Option Part := do
  match supplied with
  | some (.type t h) =>
    let v := viewed t h
    guard (v.ground == some t)
    return v
  | some _ => none
  | none =>
    let v ← fallback ()
    guard v.ground.isSome
    return v

theorem explicitDefault (x : Supplied) (a b : Unit → Option Part) :
    chooseType (some x) a = chooseType (some x) b := by cases x <;> rfl

theorem omittedDefault {f : Unit → Option Part} {x} (ok : chooseType none f = some x) :
    f () = some x ∧ x.ground.isSome := by
  simp only [chooseType,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨v,read,_,check,rfl⟩ := ok
  refine ⟨read,?_⟩
  cases h : v.ground <;> simp [guard,h] at check ⊢

end Production.Standard.General.Source.Raw.Types
