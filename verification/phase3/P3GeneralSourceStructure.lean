import P3GeneralSourceEntry

/- Interpret the tree once per environment. Children keep their original
   spans. An omitted role and a role whose child did not elaborate are
   different cases. A clause chooses which child judgments it needs. -/
namespace Production.Standard.General.Source.Raw
open ThorFrontParse (Tree txt)
open PartC (Site)
open Reference.Surface Sequence.Fold
set_option autoImplicit false

abbrev Parts (α : Type) := List (Tree × α)

variable {α : Type}

def fold (f : Tree → Parts α → α) : Tree → α
  | t@(.node _ xs _ _) => f t (xs.map fun x => (x,fold f x))

def part (xs : Parts α) (span : ThorIndexRoute.Span) : Option α :=
  (Opened.unique xs (fun x => x.1.span == span)).map Prod.snd

def role (t : Tree) (xs : Parts (Option α)) (name : String) : Option α := do
  let span ← (header t).wire.roles.lookup name
  (part xs span).join

def named (t : Tree) (xs : Parts (Option α)) (name : String) : Option (List α) := do
  let spans ← (header t).wire.groups.lookup name
  spans.mapM fun span => (part xs span).join

theorem immediate {xs : List Tree} (f : Tree → α) (span : ThorIndexRoute.Span) :
    part (xs.map fun t => (t,f t)) span =
      (Opened.unique xs (·.span == span)).map f := by
  unfold part Opened.unique
  rw [List.filter_map]
  simp only [Function.comp_def]
  cases xs.filter (·.span == span) with
  | nil => rfl
  | cons x rest => cases rest <;> rfl

-- Reuse lexical lookup for predeclared identifiers. Only a successful
-- scope with an absent spelling can reach the predeclared environment.
def binding (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (t : Tree)
    (blocks : Frames := []) : Option (String ⊕ Names.Entry) := do
  let use ← useAt u t blocks
  let ref ← Catalog.locate s.project a use
  if (ref.scope.lookup use.root).isNone && use.member.isNone then
    return .inl use.root
  return .inr (← Catalog.resolve s.project a use)

theorem unshadowed {s a u t blocks name} (hit : binding s a u t blocks = some (.inl name)) :
    ∃ use ref, useAt u t blocks = some use ∧ Catalog.locate s.project a use = some ref ∧
      use.root = name ∧ use.member = none ∧ ref.scope.lookup name = none := by
  simp only [binding,bind,Option.bind_eq_some_iff] at hit
  obtain ⟨use,found,ref,ok,rest⟩ := hit
  split at rest
  · rename_i free
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at free
    simp at rest
    exact ⟨use,ref,found,ok,rest,free.2,rest ▸ free.1⟩
  · simp [Option.bind_eq_some_iff] at rest

-- A global reference can expand through an alias. Remove its exact
-- declaration key from the path on descent. Sibling uses are independent.
def declarations (s : Universe) : List Site := s.project.units.flatMap fun unit =>
  unit.files.flatMap fun f => f.entries.map fun e => e.item.site

def expandBy (source : Site → Option Decl)
    (rule : (Site → Option α) → Decl → Option α) (remaining : List Site) (k : Site) :
    Option α :=
  if _h : k ∈ remaining then do
    let d ← source k
    guard (!variableGroup d.binder.declaration)
    rule (expandBy source rule (remaining.erase k)) d
  else none
termination_by remaining.length
decreasing_by
  rw [List.length_erase_of_mem _h]
  exact Nat.sub_lt (List.length_pos_of_mem _h) (by decide)

def expand (s : Universe) (a : Catalog.Answers) (rule : (Site → Option α) → Decl → Option α) :=
  expandBy (declared s a) rule

theorem absent {s a} (rule : (Site → Option α) → Decl → Option α)
    {ks k} (missing : k ∉ ks) : expand s a rule ks k = none := by
  rw [expand,expandBy,dite_eq_right missing]

end Production.Standard.General.Source.Raw
