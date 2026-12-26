import P3GeneralDialect

namespace Production.Standard.General.Names
open PartC
set_option autoImplicit false

-- Entries are declaration identities (or whole overload groups).
-- A mutable global is a reference to its declaration, never a copy
-- of the global's value. Only original package declarations can be
-- traversed to compute exports.
inductive Visibility where
  | external
  | packageOnly
  | fileOnly
  deriving DecidableEq

structure Entry where
  name : String
  site : Site
  visibility : Visibility
  candidates : List Callee
  deriving DecidableEq

structure Package where
  name : String
  identity : Site
  active : List Entry

def exports (p : Package) := (p.active.filter fun d => d.visibility == .external).map
  fun d => (d.name,d)

inductive Request where
  | qualified (ns : Option String)
  | selected (ns : Option String) (first : String) (more : List String)
  | all

inductive Binding where
  | namespaceAt (file : Site)
  | original (decl : Entry)
  deriving DecidableEq

abbrev Frame := List (String × Binding)
def namespaceEntry (p : Package) (alias : Option String) : Frame :=
  let x := alias.getD p.name
  if x = "_" then [] else [(x,.namespaceAt p.identity)]

def expose (p : Package) : Request → Option Frame
  | .qualified alias => some (namespaceEntry p alias)
  | .selected alias x xs => do
    let entries ← (x::xs).mapM fun n => do
      let entry ← (exports p).lookup n
      return (n,Binding.original entry)
    return namespaceEntry p alias ++ entries
  | .all => some (namespaceEntry p none ++
      (exports p).map fun (n,e) => (n,.original e))

def file (own : Frame) (imports : List (Package × Request)) : Option Frame := do
  let opened ← imports.mapM fun (p,request) => expose p request
  let scope := own ++ opened.flatten
  guard (scope.map Prod.fst).Nodup
  return scope

theorem distinct {own imports scope} (ok : file own imports = some scope) :
    (scope.map Prod.fst).Nodup := by
  unfold file at ok
  obtain ⟨opened,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at ok
  split at ok
  · cases ok
    assumption
  · contradiction

theorem visible {p : Package} {n e} (found : (n,e) ∈ exports p) :
    e ∈ p.active ∧ e.name = n ∧ e.visibility = .external := by
  obtain ⟨d,active,eq⟩ := List.mem_map.mp found
  obtain ⟨inside,publicName⟩ := List.mem_filter.mp active
  simp only [Prod.mk.injEq] at eq
  cases eq.2
  exact ⟨inside,eq.1,beq_iff_eq.mp publicName⟩

theorem requested {p : Package} {n : String} {entry : Entry}
    (found : (exports p).lookup n = some entry) (ns) :
    expose p (.selected ns n []) =
      some (namespaceEntry p ns ++ [(n,.original entry)]) := by
  simp [expose,found]

-- Native feature settings are per feature and per file. A promoted
-- field selection remains an Odin lookup (including conflicts).
def enable (source : Dialect.Source) (specified : Option Bool)
    (native requested : Bool) :=
  specified.getD (native || (source != .odin && requested))

theorem explicit (source native requested flag) :
    enable source (some flag) native requested = flag := rfl

theorem original (native requested) :
    enable .odin none native requested = native := by simp [enable]

-- An overload resolution step keeps all candidates tied at the best
-- native rank. Resolving a name by declaration order is inadmissible.
structure Eligible (α : Type) where
  declaration : Callee
  data : α
  rank : Nat

variable {α : Type}
def best (xs : List (Eligible α)) :=
  xs.filter fun a => xs.all (fun b => a.rank ≤ b.rank)

def resolve (xs : List (Eligible α)) : Option (Eligible α) :=
  match best xs with
  | [winner] => some winner
  | _ => none

theorem unique {xs : List (Eligible α)} {x} (won : resolve xs = some x) :
    x ∈ xs ∧ (∀ y ∈ xs, x.rank ≤ y.rank) ∧
      (∀ y ∈ xs, x.rank = y.rank → x = y) := by
  have chosen : best xs = [x] := by
    unfold resolve at won
    split at won
    · cases won
      assumption
    · contradiction
  have mem : x ∈ best xs := by simp [chosen]
  simp [best] at mem
  refine ⟨mem.1,mem.2,?_⟩
  intro y inside same
  have inBest : y ∈ best xs := by
    simp [best,inside,← same]
    exact mem.2
  rw [chosen] at inBest
  exact (List.mem_singleton.mp inBest).symm
end Production.Standard.General.Names

