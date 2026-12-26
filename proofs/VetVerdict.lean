import Std

/- The search tree overapproximates control flow. A candidate failing path
   is a counterexample only with independent feasibility evidence. A gap
   includes any unexplored suffix, including a pending branch at timeout. -/
namespace VetVerdict
inductive Search where
  | finished
  | gap
  | candidate (feasible : Bool)
  | split (a b : Search)

def Search.closed : Search → Bool
  | .finished => true
  | .gap | .candidate _ => false
  | .split a b => a.closed && b.closed

def Search.witness : Search → Bool
  | .candidate reachable => reachable
  | .split a b => a.witness || b.witness
  | _ => false

inductive Complete : Search → Prop
  | finished : Complete .finished
  | split : Complete a → Complete b → Complete (.split a b)

inductive Reachable : Search → Prop
  | hit : Reachable (.candidate true)
  | left : Reachable a → Reachable (.split a b)
  | right : Reachable b → Reachable (.split a b)

theorem exhaustive (s : Search) : s.closed = true ↔ Complete s := by
  induction s with
  | finished => exact ⟨fun _ => .finished, fun _ => rfl⟩
  | gap | candidate _ => exact ⟨by simp [Search.closed], fun h => nomatch h⟩
  | split a b ha hb =>
    simp only [Search.closed, Bool.and_eq_true, ha, hb]
    exact ⟨fun h => .split h.1 h.2, fun | .split x y => ⟨x,y⟩⟩

theorem witnessed (s : Search) : s.witness = true ↔ Reachable s := by
  induction s with
  | finished | gap => exact ⟨by simp [Search.witness], fun h => nomatch h⟩
  | candidate b =>
    cases b
    · exact ⟨by simp [Search.witness], fun h => nomatch h⟩
    · exact ⟨fun _ => .hit, fun _ => rfl⟩
  | split a b ha hb =>
    simp only [Search.witness, Bool.or_eq_true, ha, hb]
    exact ⟨fun h => h.elim Reachable.left Reachable.right,
      fun | .left x => .inl x | .right y => .inr y⟩

inductive Verdict where | proved | violation | openGoal
  deriving DecidableEq

-- The alternative is a complete proof from the entry point, never a suffix.
def decideProject (startup witness complete alternative : Bool) : Verdict :=
  if !startup then .openGoal else if witness then .violation
  else if complete || alternative then .proved else .openGoal

theorem unsafe_exact (s : Search) (start alt : Bool) :
    decideProject start s.witness s.closed alt = .violation ↔
    start = true ∧ Reachable s := by
  rw [← witnessed]
  cases start <;> cases s.witness <;> simp [decideProject] <;> split <;> simp

theorem safe_exact (s : Search) (start alt : Bool) :
    decideProject start s.witness s.closed alt = .proved ↔
    start = true ∧ ¬ Reachable s ∧ (Complete s ∨ alt = true) := by
  rw [← witnessed, ← exhaustive]
  cases start <;> cases s.witness <;> cases s.closed <;> cases alt <;> decide

theorem exhausted (start : Bool) (s : Search) (gap : ¬ Complete s)
    (none : ¬ Reachable s) : decideProject start s.witness s.closed false = .openGoal := by
  rw [← exhaustive] at gap
  rw [← witnessed] at none
  simp [decideProject, Bool.eq_false_iff.mpr gap, Bool.eq_false_iff.mpr none]

-- One site may allocate on several exits. No observation is not a proof.
-- A positive observation must never erase an earlier outstanding owner.
def observe (old : Option Bool) (released : Bool) : Option Bool :=
  some (old.getD true && released)

theorem observation_exact (xs : List Bool) (old : Option Bool) :
    xs.foldl observe old = some true ↔
      old ≠ some false ∧ (old = some true ∨ xs ≠ []) ∧ ∀ x ∈ xs, x = true := by
  induction xs generalizing old with
  | nil => cases old <;> simp <;> grind
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    cases old with
    | none => cases x <;> simp [observe]
    | some y => cases x <;> cases y <;> simp [observe]

theorem outstanding_sticks (xs : List Bool) :
    xs.foldl observe (some false) = some false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

-- A second *complete* proof may fill gaps but cannot overwrite evidence.
def compatible (old next : Option Bool) := old.isNone || old == next

theorem replace_preserves (old next : Option Bool) (ok : compatible old next) :
    (∀ x, old = some x → next = some x) := by
  intro x h
  symm
  simpa [compatible, h] using ok

inductive Kind where | lifetime | owner | callback | budget

-- The extra fact is specific to the kind, never shared between checks.
-- Both callers of this rule must provide a finished proof of the indicated
-- scope. The project decision never takes lint suppression as an input.
def discharge (kind : Kind) (project sites extra : Bool) : Bool :=
  match kind with
  | .lifetime => sites || (project && extra)
  | .owner => sites && extra
  | .callback | .budget => project && sites && extra

structure Evidence where
  covers : Nat → Bool
  partition : Nat → Bool
  owners : Nat → List Bool
  callbacks : Nat → Bool
  audited : Bool

def fact (e : Evidence) (atSite : Nat) : Kind → Bool
  | .lifetime => e.partition atSite
  | .owner => (e.owners atSite).foldl observe none == some true
  | .callback => e.callbacks atSite
  | .budget => e.audited

-- Independent specification over the complete nonempty list of locations
-- associated with a finding, and all allocation observations at its origin.
def Justified (e : Evidence) (project : Bool) (k : Kind) (origin : Nat) (rest : List Nat) :=
  let allSites := ∀ i ∈ origin :: rest, e.covers i = true
  match k with
  | .lifetime => allSites ∨ (project = true ∧ e.partition origin = true)
  | .owner => allSites ∧ e.owners origin ≠ [] ∧ ∀ b ∈ e.owners origin, b = true
  | .callback => project = true ∧ allSites ∧ e.callbacks origin = true
  | .budget => project = true ∧ allSites ∧ e.audited = true

theorem discharge_exact (e : Evidence) (project : Bool) (k : Kind) (o : Nat) (xs : List Nat) :
    discharge k project ((o :: xs).all e.covers) (fact e o k) = true ↔
      Justified e project k o xs := by
  cases k <;> simp [discharge, Justified, fact, List.all_eq_true, observation_exact, and_assoc]

def label : Verdict → String
  | .proved => "safe"
  | .violation => "unsafe"
  | .openGoal => "undetermined"

def bits := [false, true]
end VetVerdict

open VetVerdict

def VetVerdict.emit : IO Unit := do
  IO.println "// Generated by tools/check_vet_proof.py --write from VetVerdict.lean. Do not edit."
  IO.println "pub(super) fn verdict(start: bool, witness: bool, complete: bool, alternative: bool) -> &'static str {"
  IO.println "    match (start, witness, complete, alternative) {"
  for a in bits do
    for b in bits do
      for c in bits do
        for d in bits do
          IO.println s!"        ({a}, {b}, {c}, {d}) => \"{label (decideProject a b c d)}\","
  IO.println "    }\n}"
  IO.println "#[derive(Clone, Copy, PartialEq, Eq)]"
  IO.println "pub(super) enum Kind { Lifetime, Owner, Callback, Budget }"
  IO.println "pub(super) fn discharge(kind: Kind, project: bool, sites: bool, extra: bool) -> bool {"
  IO.println "    match (kind, project, sites, extra) {"
  for (k,name) in [(Kind.lifetime,"Lifetime"),(.owner,"Owner"),(.callback,"Callback"),(.budget,"Budget")] do
    for p in bits do
      for s in bits do
        for e in bits do
          IO.println s!"        (Kind::{name}, {p}, {s}, {e}) => {discharge k p s e},"
  IO.println "    }\n}"
  let states := [none, some false, some true]
  let showState : Option Bool → String := fun v =>
    match v with | none => "None" | some b => s!"Some({b})"
  IO.println "pub(super) fn observe(old: Option<bool>, released: bool) -> Option<bool> {"
  IO.println "    match (old, released) {"
  for old in states do
    for released in bits do
      IO.println s!"        ({showState old}, {released}) => {showState (observe old released)},"
  IO.println "    }\n}"
  IO.println "pub(super) fn compatible(old: Option<bool>, next: Option<bool>) -> bool {"
  IO.println "    match (old, next) {"
  for old in states do
    for next in states do
      IO.println s!"        ({showState old}, {showState next}) => {compatible old next},"
  IO.println "    }\n}"
