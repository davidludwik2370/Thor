import P3GeneralVariadic

namespace Production.Standard.General.Source.Sequence.Fold.Ranking
open PartC (Callee)
open Application Inference
set_option autoImplicit false

-- The inherited checker supplies successful argument conversion
-- distances after specialization. Use the pinned Odin score in the
-- winning direction (larger is better). Keep penalties signed.
def weight (distance : Nat) (variadic := false) : Int :=
  Int.ofNat (301 - (distance * distance + if variadic then distance + 1 else 0))

inductive Grade where
  | actual (distance : Nat)
  | fallback (distance : Nat)
  | variadic (distances : List Nat)
  | emptyRest

def Grade.points : Grade → Int
  | .actual d => weight d
  | .fallback d => weight d - weight 0 - 1
  | .variadic ds => (ds.map (fun d => weight d true)).sum
  | .emptyRest => -(weight 0 + weight 1 + 1)

-- Distances for nonidentity conversions include native #any_int,
-- contextual literals, subtyping and broadcasting. A typed exact
-- match cannot be demoted by inventing a different distance.
def Grade.fits (actual : Option Inference.Operand) (formal : Ground) (isType : Bool)
    (kind : Variadic.Role) : Grade → Prop
  | .fallback _ => kind = .fixed ∧ actual = none
  | .emptyRest => kind = .empty ∧ actual = none
  | .variadic ds => kind = .elements ds.length ∧ actual.isSome ∧ ds ≠ []
  | .actual n => (kind = .fixed ∨ kind = .named) ∧ match actual with
    | none => False
    | some (.typed t) => if isType then n = 1 ∨ n = 10 else (n = 0 ↔ t = formal)
    | some (.constant t) => t = formal → n = 1
    | some .contextual => True

structure Native where
  grades : List Grade
  features : Nat

def conforms (d : Declaration) (scheme : Scheme) (v : Variadic.View) (obs : Native) : Prop :=
  obs.grades.length = d.original.inputs.length ∧
  ∃ groups slots, associate d v.call = some groups ∧
    place (groups.map Group.original) v.raw = some slots ∧
    ∀ i f (g : Grade), d.original.inputs[i]? = some f → obs.grades[i]? = some g →
      g.fits (slots.lookup i) f.param.type (d.typeInputs.contains f.name)
        (Variadic.role scheme v i f.name)

def prefer (generated constant constrained : Bool) : Int :=
  if !generated then 0 else if constant then 2 else if constrained then -1 else -2

def total (top : Nat) (grades : List Grade) (features : Nat) (bonus : Int) :=
  (grades.map Grade.points).sum + bonus + if top = 0 then 0 else weight (top - features)

-- A native argument check is per candidate, even for the same source
-- literal. The distance and converted value come from the SAME check.
-- Only the winning candidate's values reach the activation. An unknown
-- runtime operand cannot become a known static value by this route.
structure Conversion where
  hint : Inference.Operand
  distance : Nat
  -- A positive conversion distance may change the representation.
  -- It does not permit using a reply for a different source operand.
  original : Option PartC.Value
  result : Option PartC.Value

-- Return the expected type and distance at a written position, before
-- packing the rest arguments. A named rest and a spread take the
-- whole slice. Ordinary positional rest arguments take its elements.
def destination (d : Declaration) (s : Scheme) (spread : Bool) (grades : List Grade)
    (label : Option String) (index : Nat) : Option (Ground × Nat) := do
  let i := match label with
    | some name => (d.original.inputs.map Linking.Formal.name).idxOf name
    | none => min index (s.rest.getD index)
  let param ← d.original.inputs[i]?
  let grade ← grades[i]?
  let ty := param.param.type
  match grade with
  | .actual distance => return (ty,distance)
  | .variadic ds =>
    guard (label.isNone && s.rest == some i)
    let .slice element := ty | none
    let dist ← ds[index-i]?
    return (if spread then ty else element,dist)
  | _ => none

abbrev NativeCheck := Ground → Option Conversion

def Conversion.applies (c : Conversion) (before : Option PartC.Value) (cost : Nat) : Bool :=
  c.original == before && c.distance == cost && before.isSome == c.result.isSome &&
    (c.distance != 0 || before == c.result)

def convert (d : Declaration) (s : Scheme) (spread : Bool) (grades : List Grade)
    (src : Invocation) (xs : List (List NativeCheck)) : Option (Invocation × Raw) := do
  guard (src.args.length == xs.length)
  let mut index := 0
  let mut reversed := []
  let mut types := []
  for (a,cs) in src.args.zip xs do
    guard (a.values.length == cs.length)
    let mut values := []
    let mut hints := []
    for (v,check) in a.values.zip cs do
      let (target,cost) ← destination d s spread grades a.label index
      let c ← check target
      guard (c.applies v cost)
      values := c.result :: values
      hints := c.hint :: hints
      index := index + 1
    types := hints.reverse :: types
    reversed := {a with values := values.reverse} :: reversed
  return (⟨src.callee,reversed.reverse⟩,types.reverse)

structure Group where
  syntaxAtCall : Invocation
  conversions : Callee → List (List NativeCheck)
  spread : Bool
  pack : Callee → Variadic.Pack
  view : Callee → Variadic.View
  declaration : Callee → Declaration
  scheme : Callee → Scheme
  native : Callee → Native

def score (g : Group) (top : Nat) (k : Callee) :=
  let d := g.declaration k
  let obs := g.native k
  let constant := d.erased.any fun n => !d.typeInputs.contains n
  let s := g.scheme k
  let generated := !d.erased.isEmpty || !s.implicitTypes.isEmpty || s.valueDimensions
  total top obs.grades obs.features (prefer generated constant (s.implicitTypes.any Pattern.constrained))

def candidate (g : Group) (k : Callee) : Option Variadic.View := do
  let (call,raw) ← convert (g.declaration k) (g.scheme k) g.spread (g.native k).grades
    g.syntaxAtCall (g.conversions k)
  Variadic.project call raw (g.scheme k).rest g.spread (g.pack k)

theorem sameInput {c : Conversion} {before slot} (ok : c.applies before slot) :
    c.original = before := by
  simp [Conversion.applies] at ok
  exact ok.1.1.1

theorem preservesIdentity {c : Conversion} {before slot} (ok : c.applies before slot)
    (exactMatch : c.distance = 0) : before = c.result := by
  simp [Conversion.applies,exactMatch] at ok
  exact ok.2

theorem known {c : Conversion} {before slot} (ok : c.applies before slot) :
    before.isSome = c.result.isSome := by
  simp [Conversion.applies] at ok
  exact ok.1.2

-- Compute the feature baseline only over the surviving candidates.
-- Give equal scores equal ranks. No list-position tie break.
noncomputable def peak (g : Group) (ps : List Conditions.Proposal) :=
  ((ps.filter fun p => Conditions.allowed p == some true).map fun p =>
    (g.native p.header.key).features).foldl max 0

def Ranked (tags : TypeTokens) (layouts : Layouts) (g : Group)
    (ps : List Conditions.Proposal) : Prop :=
  ∀ p ∈ ps,
    let k := p.header.key
    Binds tags layouts (g.declaration k) (g.scheme k) (g.view k).raw (g.view k).call p.types ∧
    (candidate g k = some (g.view k) ∧
      conforms (g.declaration k) (g.scheme k) (g.view k) (g.native k)) ∧
    (Conditions.allowed p = some true → ∀ q ∈ ps, Conditions.allowed q = some true →
      (p.rank ≤ q.rank ↔ score g (peak g ps) q.header.key ≤ score g (peak g ps) k))

theorem tie {tags layouts g ps p q}
    (ready : Ranked tags layouts g ps)
    (a : p ∈ ps) (b : q ∈ ps)
    (pa : Conditions.allowed p = some true) (qb : Conditions.allowed q = some true)
    (same : score g (peak g ps) p.header.key = score g (peak g ps) q.header.key) :
    p.rank = q.rank :=
  Nat.le_antisymm (((ready p a).2.2 pa q b qb).mpr (by simp [same]))
    (((ready q b).2.2 qb p a pa).mpr (by simp [same]))

theorem winner {tags layouts g ps table cell}
    (ready : Ranked tags layouts g ps) (selected : Conditions.select table ps = some cell) :
    ∃ p ∈ ps, cell.declared = p.header ∧
      Binds tags layouts (g.declaration p.header.key) (g.scheme p.header.key)
        (g.view p.header.key).raw (g.view p.header.key).call p.types ∧
      ∀ q ∈ ps, Conditions.allowed q = some true →
        score g (peak g ps) q.header.key ≤ score g (peak g ps) p.header.key := by
  obtain ⟨p,mem,ok,_,rfl,best⟩ := Conditions.justified selected
  exact ⟨p,mem,rfl,(ready p mem).1,fun q other valid =>
    ((ready p mem).2.2 ok q other valid).mp (best q other valid)⟩

end Production.Standard.General.Source.Sequence.Fold.Ranking


