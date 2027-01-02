import HSpecialize

namespace Practical.Hardening.Selection
open Practical.Hardening Practical.Hardening.Control Practical.Hardening.Specialize
open Practical.Hardening.Execution (Op)
set_option autoImplicit false

inductive Cell where
  | unknown
  | nil
  | known (d : Target)

abbrev Store := Nat → Cell
-- The projection onto callback writes labels each literal installation by
-- its destination and its captured type arguments. Cells are resolved
-- locations, including fields and table elements. Copies read the old store.
abbrev Labels := Nat → Nat × Cell

def dst (l : Labels) : Op → Option Nat
  | .create i => some (l i).1
  | .use (.copy a _) => some a
  | .use (.drop a) => some a
  | _ => none

def step (l : Labels) (s : Store) (op : Op) : Store := fun i =>
  if dst l op = some i then
    match op with
    | .create n => (l n).2
    | .use (.copy _ j) => s j
    | _ => .unknown
  else s i

def run (l : Labels) (s : Store) (ops : List Op) := ops.foldl (step l) s

theorem preserved {l ops i} (h : ∀ op ∈ ops, dst l op ≠ some i) (s : Store) :
    run l s ops i = s i := by
  induction ops generalizing s with
  | nil => rfl
  | cons a ops ih =>
    have keep := h a (by simp)
    rw [run,List.foldl_cons,← run,ih (fun op m => h op (by simp [m]))]
    simp [step,keep]

theorem saved {l ops dest} (h : ∀ op ∈ ops, dst l op ≠ some dest)
    (s : Store) (src : Nat) (before : List Op) :
    run l s (before ++ .use (.copy dest src) :: ops) dest = run l s before src := by
  rw [run,List.foldl_append,List.foldl_cons,← run,preserved h]
  simp [step,dst,run]

theorem replaced {l : Labels} {ops : List Op} {n : Nat}
    (h : ∀ op ∈ ops, dst l op ≠ some (l n).1) (s : Store) :
    run l s (.create n :: ops) (l n).1 = (l n).2 := by
  rw [run,List.foldl_cons,← run,preserved h]
  simp [step,dst]

structure Site where
  body : Code
  start : Store
  labels : Labels
  slot : Nat
  actual : Ty

-- A stopped route never reaches the call. A normal route reaching a nil
-- or unknown cell cannot justify a body summary. A checked nil trap can
-- instead be represented by a stop before the call.
def key (q : Site) : Option Outcome → Option Key
  | some (.normal ops _ _) =>
    match run q.labels q.start ops q.slot with
    | .known d => resolve d q.actual
    | _ => none
  | _ => none

def ready (q : Site) : Option Outcome → Bool
  | some (.stopped _) => true
  | o => (key q o).isSome

def collect (q : Site) (fuel : Nat) :=
  let xs := Explore.rows fuel (beginAt q.body)
  if xs.all (ready q) then some (xs.filterMap (key q)) else none

def Chooses (q : Site) (k : Key) :=
  ∃ env ops late out d, Finishes env (beginAt q.body) (.normal ops late out) ∧
    run q.labels q.start ops q.slot = .known d ∧ solves d q.actual k

def Complete (q : Site) (fuel : Nat) :=
  (∀ env, ¬ Beyond env fuel (beginAt q.body)) ∧
  (∀ env, ¬ Finishes env (beginAt q.body) .invalid) ∧
  ∀ env ops late out, Finishes env (beginAt q.body) (.normal ops late out) →
    ∃ d k, run q.labels q.start ops q.slot = .known d ∧ solves d q.actual k

theorem normal (q : Site) (ops late out k) :
    key q (some (.normal ops late out)) = some k ↔
      ∃ d, run q.labels q.start ops q.slot = .known d ∧ solves d q.actual k := by
  unfold key
  cases h : run q.labels q.start ops q.slot <;> simp [h,solve]

theorem total (q : Site) (fuel : Nat) :
    (Explore.rows fuel (beginAt q.body)).all (ready q) ↔ Complete q fuel := by
  rw [List.all_eq_true]
  constructor
  · intro yes
    have closed : none ∉ Explore.rows fuel (beginAt q.body) :=
      fun m => Bool.false_ne_true (yes _ m)
    refine ⟨fun env b => closed (Explore.frontier.mpr ⟨env,b⟩),
      fun env bad => Bool.false_ne_true (yes _ ((Explore.completePaths closed _).mpr ⟨env,bad⟩)),?_⟩
    intro env ops late out fin
    have h := yes _ ((Explore.completePaths closed _).mpr ⟨env,fin⟩)
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (show (key q (some (.normal ops late out))).isSome from h)
    obtain ⟨d,atSlot,ok⟩ := (normal _ _ _ _ _).mp hk
    exact ⟨d,k,atSlot,ok⟩
  · rintro ⟨all,valid,yes⟩ opt mem
    have closed : none ∉ Explore.rows fuel (beginAt q.body) :=
      fun m => (Explore.frontier.mp m).elim fun e b => all e b
    cases opt with
    | none => contradiction
    | some o =>
      obtain ⟨env,fin⟩ := (Explore.completePaths closed _).mp mem
      cases o with
      | invalid => exact (valid env fin).elim
      | stopped _ => rfl
      | normal ops late out =>
        obtain ⟨d,k,h,x⟩ := yes _ _ _ _ fin
        exact Option.isSome_iff_exists.mpr ⟨k,(normal q ops late out k).mpr ⟨d,h,x⟩⟩

theorem collected {q fuel ks} (ok : collect q fuel = some ks) :
    Complete q fuel ∧ ∀ k, k ∈ ks ↔ Chooses q k := by
  unfold collect at ok
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i h
  cases ok
  have closed : none ∉ Explore.rows fuel (beginAt q.body) :=
    fun m => Bool.false_ne_true (List.all_eq_true.mp h none m)
  refine ⟨(total q fuel).mp h,fun k => ?_⟩
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨opt,m,eq⟩
    cases opt with
    | none => contradiction
    | some o =>
      obtain ⟨e,fin⟩ := (Explore.completePaths closed _).mp m
      cases o with
      | normal ops late out =>
        obtain ⟨d,ok⟩ := (normal _ _ _ _ _).mp eq
        exact ⟨e,ops,late,out,d,fin,ok⟩
      | _ => contradiction
  · rintro ⟨e,ops,late,out,d,fin,ok⟩
    exact ⟨_,(Explore.completePaths closed _).mpr ⟨e,fin⟩,(normal _ _ _ _ _).mpr ⟨d,ok⟩⟩

theorem refusal (q : Site) (fuel : Nat) : collect q fuel = none ↔ ¬ Complete q fuel := by
  unfold collect
  rw [← total]
  dsimp only
  split <;> simp_all

-- Run the earlier ownership proof separately on every selected body,
-- with lookup indexed by the declaration AND the complete substitution.
structure Library where
  entry : Storage.State
  shape : List Bool
  body : Key → Option Route.Routine

def request (b : Library) (k : Key) : Route.Call :=
  ⟨b.entry,[],.literal (some 0),b.shape,fun _ => b.body k⟩

def check (q : Site) (b : Library) (fuel : Nat) :=
  (collect q fuel).any fun ks =>
    ks.all fun k => Cache.siteOK (Linked.site (Route.lower (request b k) fuel))

theorem coverage {q b fuel} (valid : Storage.Valid b.entry) (yes : check q b fuel) :
    Complete q fuel ∧ ∀ k, Chooses q k →
      ∃ r, b.body k = some r ∧ (∀ env, ¬ Beyond env fuel (beginAt r.body)) ∧
        ∀ env o, Finishes env (beginAt r.body) o → Route.Checked b.entry r b.shape o := by
  unfold check at yes
  cases eq : collect q fuel with
  | none => rw [eq] at yes; contradiction
  | some ks =>
    rw [eq,Option.any_some,List.all_eq_true] at yes
    obtain ⟨c,h⟩ := collected eq
    refine ⟨c,fun k chose => ?_⟩
    exact Route.accepted (c := request b k) (k := 0) valid
      (yes k ((h k).mpr chose)) .value

end Practical.Hardening.Selection
