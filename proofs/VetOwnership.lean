/-
Ownership after name resolution. An identity includes its allocation generation.
A loan's roots overapproximate the concrete source. Invalidation is forward:
a conflicting access makes any *future* use of the old loan illegal. The
extracted rules operate on one pair of accesses at a time.
-/
import Std
namespace VetOwnership

def conflict (overlap sameLineage incomingExclusive oldExclusive : Bool) : Bool :=
  overlap && !sameLineage && (incomingExclusive || oldExclusive)

def admit (live invalid needsOwner whole : Bool) : Bool :=
  live && !invalid && (!needsOwner || whole)

structure View where
  roots : List Nat
  whole : Bool
  invalid : Bool

abbrev Heap := Nat → Bool

def permitted (h : Heap) (v : View) (move : Bool) : Bool :=
  admit (v.roots.all h) v.invalid move v.whole

theorem all_origins {h : Heap} {v : View} {move : Bool} {actual : Nat}
    (ok : permitted h v move) (source : actual ∈ v.roots) :
    h actual ∧ v.invalid = false ∧ (move = true → v.whole = true) := by
  simp [permitted, admit] at ok
  exact ⟨ok.1.1 actual source, ok.1.2, fun hm => by simpa [hm] using ok.2⟩

def join (a b : View) : View :=
  ⟨a.roots ++ b.roots, false, a.invalid || b.invalid⟩

theorem joined_view {h : Heap} {a b : View} {move : Bool} {actual : Nat}
    (ok : permitted h (join a b) move)
    (possible : actual ∈ a.roots ∨ actual ∈ b.roots) :
    h actual ∧ move = false ∧ a.invalid = false ∧ b.invalid = false := by
  have facts := all_origins ok (actual := actual) (by simpa [join] using possible)
  simp [join] at facts
  exact ⟨facts.1, facts.2.2, facts.2.1⟩

def retire (h : Heap) (x : Nat) : Heap := fun y => if y = x then false else h y

theorem no_stale {h : Heap} {v : View} {x : Nat} (source : x ∈ v.roots) (move : Bool) :
    permitted (retire h x) v move = false := by
  cases eq : permitted (retire h x) v move with
  | false => rfl
  | true => simpa [retire] using (all_origins eq source).1

def after (v : View) (overlap same incoming old : Bool) : View :=
  { v with invalid := v.invalid || conflict overlap same incoming old }

theorem exclusive_until_last_use {h : Heap} {v : View} {incoming old : Bool}
    (used : permitted h (after v true false incoming old) false) :
    incoming = false ∧ old = false := by
  simp [permitted, admit, after, conflict] at used
  exact used.2.2

-- A registration records the first outgoing edge it can affect. Later
-- statements cannot retroactively install a cleanup on an earlier exit.
def pending (edge : Nat) (registrations : List (Nat × Nat)) : List Nat :=
  ((registrations.filter fun item => decide (item.1 ≤ edge)).reverse).map Prod.snd

theorem before_registration (registrations : List (Nat × Nat)) (key : Nat)
    {edge first : Nat} (early : edge < first) :
    pending edge (registrations ++ [(first, key)]) = pending edge registrations := by
  simp [pending, Nat.not_le.mpr early]

theorem after_registration (registrations : List (Nat × Nat)) (key : Nat)
    {edge first : Nat} (reached : first ≤ edge) :
    pending edge (registrations ++ [(first, key)]) = key :: pending edge registrations := by
  simp [pending, reached]

-- The cleanup stack contains symbols, not their old values. A binding change
-- affects the next cleanup. A second cleanup through any alias fails.
abbrev Env := Nat → Nat
def unwind (env : Env) (h : Heap) : List Nat → Option Heap
  | [] => some h
  | name :: tail =>
    if h (env name) then unwind env (retire h (env name)) tail else none

theorem unwind_live {env : Env} {h final : Heap} {todo : List Nat}
    (ok : unwind env h todo = some final) :
    (∀ x, final x → h x) ∧ (∀ name ∈ todo, h (env name) ∧ final (env name) = false) := by
  induction todo generalizing h with
  | nil =>
    simp [unwind] at ok
    subst final
    simp
  | cons name tail ih =>
    simp only [unwind] at ok
    split at ok
    next live =>
      obtain ⟨subset, done⟩ := ih ok
      have prev : ∀ x, retire h (env name) x → h x := by
        intro x
        unfold retire
        split <;> simp
      refine ⟨fun x hx => prev x (subset x hx), ?_⟩
      intro n hn
      rcases List.mem_cons.mp hn with rfl | later
      · refine ⟨live, ?_⟩
        cases test : final (env n) with
        | false => rfl
        | true => simpa [retire] using subset _ test
      · exact ⟨prev _ (done n later).1, (done n later).2⟩
    next => contradiction

theorem no_double_cleanup (env : Env) (h : Heap) (a b : Nat) (tail : List Nat)
    (alias : env a = env b) : unwind env h (a :: b :: tail) = none := by
  simp [unwind, alias, retire]

-- Uniqueness is about generations, even across unrelated intervening
-- cleanups and even when different names resolve to the same allocation.
theorem unique_cleanup {env : Env} {h final : Heap} {todo : List Nat}
    (ok : unwind env h todo = some final) : (todo.map env).Nodup := by
  induction todo generalizing h with
  | nil => simp
  | cons name tail ih =>
    simp only [unwind] at ok
    split at ok
    next =>
      refine List.nodup_cons.mpr ⟨?_, ih ok⟩
      intro found
      obtain ⟨alias, member, same⟩ := List.mem_map.mp found
      have live := ((unwind_live ok).2 alias member).1
      simp [retire, same] at live
    next => contradiction

-- Each edge describes a state *after* the defers for the scopes it leaves.
-- The invariant can identify states up to a bijection of live generations.
-- A loop has no unrolling limit. Its proof obligations apply to each branch
-- of the abstract body, including the first and final iteration.
inductive Edge where
  | fall | next | stop | ret
  deriving DecidableEq

abbrev Step (S : Type) := S → Edge → S → Prop

inductive Run {S : Type} (body : Step S) : Step S where
  | zero (s) : Run body s .fall s
  | stop {s t} : body s .stop t → Run body s .fall t
  | ret {s t} : body s .ret t → Run body s .ret t
  | more {s t u e k} : body s k t → (k = .next ∨ k = .fall) →
      Run body t e u → Run body s e u

def Goal {S : Type} (inv done returned : S → Prop) : Edge → S → Prop
  | .fall | .next => inv
  | .stop => done
  | .ret => returned

def Checks {S : Type} (body : Step S) (inv done returned : S → Prop) :=
  ∀ s k t, inv s → body s k t → Goal inv done returned k t

theorem branch {S : Type} {a b : Step S} {inv done returned : S → Prop}
    (left : Checks a inv done returned) (right : Checks b inv done returned) :
    Checks (fun s k t => a s k t ∨ b s k t) inv done returned := by
  intro s k t start h
  exact h.elim (left s k t start) (right s k t start)

theorem loop {S : Type} {body : Step S} {inv done returned : S → Prop}
    (step : Checks body inv done returned) (zero : ∀ s, inv s → done s)
    {s t k} (start : inv s) (run : Run body s k t) :
    (k = .fall ∧ done t) ∨ (k = .ret ∧ returned t) := by
  induction run with
  | zero s => exact .inl ⟨rfl, zero s start⟩
  | stop h => exact .inl ⟨rfl, step _ _ _ start h⟩
  | ret h => exact .inr ⟨rfl, step _ _ _ start h⟩
  | more h back _ ih =>
    have next := step _ _ _ start h
    apply ih
    rcases back with rfl | rfl <;> exact next

-- Replacing a live local after retiring the old generation must preserve
-- injectivity. A bijection on the surviving roots transports the entire
-- access check, including unchosen alternatives in a returned view.
theorem rename {old fresh : Heap} (f : Nat → Nat) (v : View)
    (agreement : ∀ x ∈ v.roots, fresh (f x) = old x) (move : Bool) :
    permitted fresh {v with roots := v.roots.map f} move = permitted old v move := by
  have eq : (v.roots.map f).all fresh = v.roots.all old := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_map]
    constructor
    · intro h x hx
      rw [←agreement x hx]
      exact h _ ⟨x,hx,rfl⟩
    · intro h y hy
      obtain ⟨x,hx,rfl⟩ := hy
      rw [agreement x hx]
      exact h _ hx
  simp [permitted, eq]

theorem retire_rename (f : Nat → Nat) (injective : ∀ a b, f a = f b → a = b)
    (old fresh : Heap) (same : ∀ x, fresh (f x) = old x) (x y : Nat) :
    retire fresh (f x) (f y) = retire old x y := by
  by_cases h : y = x
  · simp [retire, h]
  · have diff : f y ≠ f x := fun e => h (injective y x e)
    simp [retire, diff, h, same]

-- A conditional move changes reachability for every alias of one root.
-- The complementary outcome leaves all previous access checks unchanged.
def transfer (h : Heap) (x : Nat) (outcome guard : Bool) : Heap :=
  if outcome = guard then retire h x else h

theorem transfer_exact {h : Heap} {x : Nat} {v : View} (source : x ∈ v.roots)
    (outcome guard move : Bool) :
    permitted (transfer h x outcome guard) v move =
      (decide (outcome ≠ guard) && permitted h v move) := by
  by_cases eq : outcome = guard
  · simp [transfer, eq, no_stale source]
  · simp [transfer, eq]

-- Executable comparison cases for the compiler. The result may be borrowed
-- from either 0 or 1. Interference from 2 is independent. Always check the
-- view before the conflicting operation if it is never used afterward.
def samples : IO Unit := do
  for origin in [0,1,2] do
    for old in [false,true] do
      for incoming in [false,true] do
        for later in [false,true] do
          for release in [false,true] do
            let v := join ⟨[0],false,false⟩ ⟨[1],false,false⟩
            let h : Heap := fun _ => true
            let heap := if release then retire h origin else h
            let next := after v (v.roots.contains origin) false incoming old
            let result := if later then permitted heap next false else permitted h v false
            IO.println s!"{origin} {old} {incoming} {later} {release} {result}"

-- The allocation and its alias share one generation. Edge 0 is an early
-- exit and edge 1 reaches the bottom of the loop body. Both must discharge
-- the allocation exactly once, even when the second defer is never reached.
def cleaned (todo : List Nat) : Bool :=
  match unwind (fun _ => 0) (fun i => i == 0) todo with
  | none => false
  | some h => !h 0

def cleanupSamples : IO Unit := do
  for before in [false, true] do
    for later in [false, true] do
      for manual in [0, 1, 2] do
        let registrations : List (Nat × Nat) :=
          (if before then [(0,0)] else []) ++ (if later then [(1,1)] else [])
        let early := List.replicate manual 1 ++ pending 0 registrations
        let result := cleaned early && cleaned (pending 1 registrations)
        IO.println s!"{before} {later} {manual} {result}"

end VetOwnership

open VetOwnership
def main (args : List String) : IO Unit := do
  if args == ["--samples"] then return ← samples
  if args == ["--cleanup"] then return ← cleanupSamples
  IO.println "// Generated by lean --run proofs/VetOwnership.lean. Do not edit."
  for name in ["admit", "conflict"] do
    IO.println s!"pub(super) fn {name}(a: bool, b: bool, c: bool, d: bool) -> bool \{"
    IO.println "    match (a, b, c, d) {"
    for a in [false, true] do
      for b in [false, true] do
        for c in [false, true] do
          for d in [false, true] do
            let rule := if name == "admit" then admit else conflict
            IO.println s!"        ({a}, {b}, {c}, {d}) => {rule a b c d},"
    IO.println "    }\n}"
