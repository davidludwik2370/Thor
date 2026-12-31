import HJoin

namespace Practical.Hardening.Storage
open Practical.Own Practical.Hardening.Join
set_option autoImplicit false

-- A cell is the resolved address of a header (including record fields).
-- Different cells may hold the same generation. Copies preserve cell addresses.
structure State where
  next : Nat
  slot : Nat → Owner
  live : Owner → Bool

def Valid (s : State) :=
  (∀ i, s.slot i < s.next) ∧ ∀ o, s.live o → o < s.next

def path (i : Nat) (s : State) : Path where
  chosen := some (s.slot i)
  life o := if s.live o then .live else .dead
  view := true

def reads (states : List State) (i : Nat) :=
  let f := merge full (states.map (path i))
  states.all fun s => f.permits (s.slot i)

theorem allBranches (ss : List State) (i : Nat) :
    reads ss i ↔ ∀ s ∈ ss, s.live (s.slot i) := by
  have formedAll : ∀ p ∈ ss.map (path i), formed p := by
    intro p hp
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
    intro o _
    simp [path]
    split <;> decide
  simp only [reads,List.all_eq_true]
  constructor
  · intro ok s h
    have good := (exactRead _ _ formedAll).mp (ok s h) _ (List.mem_map_of_mem h) rfl
    simpa [path] using good
  · intro ok s h
    apply (exactRead _ _ formedAll).mpr
    intro p hp choice
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hp
    have same : t.slot i = s.slot i := Option.some.inj choice
    simp [path,← same,ok t mem]

def bind (s : State) (dst o : Nat) : State :=
  {s with slot := fun i => if i = dst then o else s.slot i}

def release (s : State) (o : Owner) : State :=
  {s with live := fun k => if k = o then false else s.live k}

def allocate (s : State) (dst : Nat) : State :=
  {next := s.next+1, slot := (bind s dst s.next).slot,
   live := fun k => if k = s.next then true else s.live k}

-- Successful replacement and retained backing are different transitions.
inductive Action where
  | inspect (i : Nat)
  | copy (dst src : Nat)
  | drop (i : Nat)
  | grow (i : Nat) (replaced : Bool)

def operand : Action → Nat
  | .inspect i | .copy _ i | .drop i | .grow i _ => i

def step (s : State) : Action → State
  | .inspect _ | .grow _ false => s
  | .copy dst src => bind s dst (s.slot src)
  | .drop i => release s (s.slot i)
  | .grow i true => allocate (release s (s.slot i)) i

theorem assigned (s : State) (dst src : Nat) :
    (step s (.copy dst src)).slot dst = s.slot src ∧
    (∀ i, i ≠ dst → (step s (.copy dst src)).slot i = s.slot i) ∧
    (step s (.copy dst src)).live = s.live := by simp [step,bind]; grind

theorem fresh (s : State) (ok : Valid s) (i : Nat) : Valid (allocate s i) := by
  constructor
  · intro j
    have bound := ok.1 j
    simp only [allocate,bind]
    split
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt bound
  · intro o h
    simp only [allocate] at h ⊢
    split at h
    · subst o; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ok.2 o h)

theorem retired (s : State) (ok : Valid s) (o : Owner) : Valid (release s o) := by
  refine ⟨ok.1,?_⟩
  intro k alive
  apply ok.2
  by_cases eq : k = o <;> simp_all [release]

theorem preserved (s : State) (ok : Valid s) (a : Action) : Valid (step s a) := by
  cases a with
  | inspect => exact ok
  | copy dst src =>
    refine ⟨?_,ok.2⟩
    intro i
    simp only [step,bind]
    split <;> apply ok.1
  | drop i => exact retired s ok _
  | grow i flag =>
    cases flag
    · exact ok
    · exact fresh _ (retired s ok _) i

theorem noRevival (s : State) (o : Owner) (old : o < s.next) (dead : s.live o = false)
    (actions : List Action) :
    o < (actions.foldl step s).next ∧ (actions.foldl step s).live o = false := by
  induction actions generalizing s with
  | nil => exact ⟨old,dead⟩
  | cons a rest ih =>
    have ne := Nat.ne_of_lt old
    apply ih
    · cases a with
      | grow _ b =>
        cases b
        · exact old
        · exact Nat.lt_succ_of_lt old
      | _ => exact old
    · cases a with
      | grow _ b => cases b <;> simp [step,allocate,release,ne,dead]
      | drop => simp [step,release,dead]
      | _ => exact dead

theorem relocation (s : State) (ok : Valid s) (i j : Nat) (distinct : i ≠ j)
    (alias : s.slot j = s.slot i) (alive : s.live (s.slot i)) :
    let old := s.slot j
    let t := step s (.grow i true)
    (step s (.grow i false)).live old ∧ t.slot j = old ∧ t.slot i ≠ old ∧
      t.live (t.slot i) ∧ ∀ rest : List Action, (rest.foldl step t).live old = false := by
  have bound := ok.1 i
  have ne := Nat.ne_of_lt bound
  dsimp only
  refine ⟨by simpa [step,alias], by simp [step,allocate,bind,release,Ne.symm distinct],
    by simp [step,allocate,bind,release,alias,Ne.symm ne], by simp [step,allocate,bind,release],?_⟩
  intro rest
  exact (noRevival _ _ (Nat.lt_succ_of_lt (ok.1 j))
    (by simp [step,allocate,release,alias,ne]) rest).2

-- Legal reads include all operations that consume a live handle. The list
-- here is in execution order, independent of the checker's branch merge.
def Legal : List Action → State → Prop
  | [], _ => True
  | a::as, s => s.live (s.slot (operand a)) ∧ Legal as (step s a)

def check : List Action → List State → Bool
  | [], _ => true
  | a::as, ss => reads ss (operand a) && check as (ss.map (step · a))

theorem sequence (as : List Action) (ss : List State) :
    check as ss ↔ ∀ s ∈ ss, Legal as s := by
  induction as generalizing ss with
  | nil => simp [check,Legal]
  | cons a rest ih =>
    simp only [check,Bool.and_eq_true,allBranches,ih,Legal,List.forall_mem_map]
    exact ⟨fun ⟨h,k⟩ s m => ⟨h s m,k s m⟩,
      fun h => ⟨fun s m => (h s m).1,fun s m => (h s m).2⟩⟩

-- The source schedules the latest registration ahead of the continuation.
def register (pending : List Action) (s : State) :=
  pending.foldl (fun cont a t => t.live (t.slot (operand a)) ∧ cont (step t a))
    (fun _ => True) s

theorem deferred (pending : List Action) (ss : List State) :
    check pending.reverse ss ↔ ∀ s ∈ ss, register pending s := by
  have unwind (ls acc : List Action) (s : State) :
      ls.foldl (fun (cont : State → Prop) a (t : State) =>
        t.live (t.slot (operand a)) ∧ cont (step t a)) (Legal acc) s =
      Legal (ls.reverse ++ acc) s := by
    induction ls generalizing acc with
    | nil => rfl
    | cons a rest ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (a::acc)
  rw [sequence]
  have eq (s : State) : register pending s = Legal pending.reverse s := by
    simpa [register,show Legal [] = (fun _ => True) from rfl] using unwind pending [] s
  simp only [eq]

end Practical.Hardening.Storage
