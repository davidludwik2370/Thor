import ThorFrontRank
import ThorFrontPolicy

namespace ThorFrontLookup
open ThorFrontPolicy

theorem installed : (include_str "../rust/src/binding_policy.rs") = rust := by decide +kernel

theorem ranked : (include_str "../rust/src/overload_policy.rs") = ThorFrontRank.rust := by decide +kernel

-- Lexical frames are searched innermost first. Candidates within a bucket
-- retain registration order. Pre-bound projections and package/import
-- fallbacks happen outside the lexical search.
structure Candidate where
  spelling : String
  file : Nat
  declaration : Nat
  slot : Nat
  facts : Facts
  active : Bool

abbrev Frame := List Candidate

def eligible (c : Candidate) := policy.test c.facts && c.active

def search (name : String) : List Frame → Option Candidate
  | [] => none
  | f :: tail =>
    ((f.filter (·.spelling == name)).find? eligible).or (search name tail)

def matchesUse (name : String) (c : Candidate) : Bool :=
  c.spelling == name && eligible c

def Admits (name : String) (c : Candidate) : Prop :=
  c.spelling = name ∧ Visible c.facts ∧ c.active = true

theorem admissible (name : String) (c : Candidate) :
    matchesUse name c = true ↔ Admits name c := by
  simp [matchesUse, eligible, Admits, correct]

theorem scan (name : String) (frames : List Frame) :
    search name frames = frames.flatten.find? (matchesUse name) := by
  induction frames with
  | nil => rfl
  | cons f fs ih =>
    simp only [search, List.flatten_cons, List.find?_append, List.find?_filter, ih]
    have same : (fun a : Candidate => decide ((a.spelling == name) = true ∧ eligible a = true)) = matchesUse name := by
      funext a
      apply Bool.eq_iff_iff.mpr
      simp [matchesUse]
    rw [same]

theorem first (name : String) (frames : List Frame) (c : Candidate) :
    search name frames = some c ↔ Admits name c ∧
      ∃ before after, frames.flatten = before ++ c :: after ∧
        ∀ d ∈ before, ¬Admits name d := by
  rw [scan,List.find?_eq_some_iff_append]
  simp [← admissible]

theorem missing (name : String) (frames : List Frame) :
    search name frames = none ↔ ∀ d ∈ frames.flatten, ¬Admits name d := by
  rw [scan,List.find?_eq_none]
  simp [admissible]

theorem shadow (name : String) (inside outside : List Frame) {c : Candidate}
    (h : search name inside = some c) :
    search name (inside ++ outside) = some c := by
  rw [scan,List.flatten_append,List.find?_append,← scan,h]
  rfl

theorem fallthrough (name : String) (inside outside : List Frame)
    (h : ∀ d ∈ inside.flatten, ¬Admits name d) :
    search name (inside ++ outside) = search name outside := by
  rw [scan,List.flatten_append,List.find?_append,← scan,(missing _ _).mpr h,scan]
  rfl

end ThorFrontLookup
