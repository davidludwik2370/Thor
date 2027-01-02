import HBridge

namespace Practical.Hardening.Execution
open Practical.Hardening.Storage
set_option autoImplicit false

-- Cells hold whole buffer headers. A local allocation issues a new generation,
-- even when it overwrites an existing header. Copying a header grants no right
-- to consume a generation borrowed at entry.
inductive Op where
  | create (dst : Nat)
  | use (act : Action)

def advance (s : State) : Op → State
  | .create i => allocate s i
  | .use a => step s a

def mutates : Action → Bool
  | .drop _ | .grow _ _ => true
  | _ => false

def allowed (first : Nat) (s : State) : Op → Bool
  | .create _ => true
  | .use a => s.live (s.slot (operand a)) &&
      (!mutates a || decide (first ≤ s.slot (operand a)))

def scan (first : Nat) (s : State) : List Op → Bool
  | [] => true
  | a::as => allowed first s a && scan first (advance s a) as

def run (s : State) (ops : List Op) := ops.foldl advance s

def protects (n : Nat) (s t : State) :=
  s.next ≤ t.next ∧ Valid t ∧ ∀ o, o < n → t.live o = s.live o

theorem trans {n s t u} (a : protects n s t) (b : protects n t u) :
    protects n s u :=
  ⟨Nat.le_trans a.1 b.1,b.2.1,fun o h => (b.2.2 o h).trans (a.2.2 o h)⟩

theorem frozen {s : State} {n : Nat} (bound : n ≤ s.next) (ok : Valid s)
    {a : Op} (yes : allowed n s a) : protects n s (advance s a) := by
  refine ⟨?_,?_,?_⟩
  · cases a with
    | create => exact Nat.le_succ _
    | use a =>
      cases a with
      | grow _ b => cases b <;> simp [advance,step,allocate,release]
      | _ => exact Nat.le_refl _
  · cases a with
    | create i => exact fresh _ ok i
    | use a => exact preserved _ ok a
  · intro o old
    have lt := Nat.ne_of_lt (Nat.lt_of_lt_of_le old bound)
    cases a with
    | create => simp [advance,allocate,lt]
    | use a =>
      cases a with
      | inspect | copy => rfl
      | drop i =>
        have right : n ≤ s.slot i := by simp [allowed,mutates,operand] at yes; exact of_decide_eq_true yes.2
        simp [advance,step,release,Nat.ne_of_lt (Nat.lt_of_lt_of_le old right)]
      | grow i b =>
        have right : n ≤ s.slot i := by simp [allowed,mutates,operand] at yes; exact of_decide_eq_true yes.2
        cases b <;> simp [advance,step,allocate,release,lt,Nat.ne_of_lt (Nat.lt_of_lt_of_le old right)]

theorem frame {s : State} {n : Nat} (bound : n ≤ s.next) (ok : Valid s)
    {ops : List Op} (yes : scan n s ops) : protects n s (run s ops) := by
  induction ops generalizing s with
  | nil => exact ⟨Nat.le_refl _,ok,fun _ _ => rfl⟩
  | cons a as ih =>
    simp only [scan,Bool.and_eq_true] at yes
    have head := frozen bound ok yes.1
    exact trans head (ih (Nat.le_trans bound head.1) head.2.1 yes.2)

theorem split {n s xs ys} :
    scan n s (xs ++ ys) ↔ scan n s xs ∧ scan n (run s xs) ys := by
  induction xs generalizing s with
  | nil => simp [scan,run]
  | cons a as ih =>
    rw [List.cons_append, scan, Bool.and_eq_true, ih, scan, Bool.and_eq_true, and_assoc]
    rfl

-- The liveness judgment is about the state immediately before the access,
-- including attempted accesses on supplied paths that never return.
def Safe (first : Nat) (s : State) (ops : List Op) :=
  ∀ left a right, ops = left ++ Op.use a :: right →
    let now := run s left
    now.live (now.slot (operand a)) ∧
      (mutates a → first ≤ now.slot (operand a))

theorem safePrefix {n s ops} (yes : scan n s ops) : Safe n s ops := by
  intro left a right eq
  subst ops
  have next := (split.mp yes).2
  simp only [scan,allowed,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq] at next
  refine ⟨next.1.1,fun write => ?_⟩
  simpa [write] using next.1.2

theorem actionRun (s : State) (xs : List Action) :
    run s (xs.map Op.use) = xs.foldl step s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih => exact ih (step s a)

-- Record actual retirements at the point of use, including relocation.
-- A retained backing is never counted as a release.
def ends : Action → Bool
  | .drop _ | .grow _ true => true
  | _ => false

def retiredBy (s : State) : List Action → List Nat
  | [] => []
  | a::as =>
    let tail := retiredBy (step s a) as
    if ends a then s.slot (operand a) :: tail else tail

theorem death {s : State} {o : Nat} (old : o < s.next) (live : s.live o)
    (xs : List Action) :
    o ∈ retiredBy s xs ↔ (xs.foldl step s).live o = false := by
  induction xs generalizing s with
  | nil => simp [retiredBy,live]
  | cons a as ih =>
    have lt : o < (step s a).next := by
      cases a with
      | grow _ b => cases b; exact old; exact Nat.lt_succ_of_lt old
      | _ => exact old
    have hit : (step s a).live o = false ↔ ends a ∧ o = s.slot (operand a) := by
      cases a with
      | grow _ b => cases b <;> simp [step,allocate,release,Nat.ne_of_lt old,live,ends,operand]
      | _ => simp [step,Storage.bind,release,live,ends,operand]
    by_cases dead : (step s a).live o = false
    · obtain ⟨kills,same⟩ := hit.mp dead
      rw [List.foldl_cons,(noRevival _ _ lt dead as).2]
      simp [retiredBy,kills,same]
    · have alive : (step s a).live o := by simpa using dead
      rw [List.foldl_cons,← ih lt alive,retiredBy]
      have miss := mt hit.mpr dead
      split <;> simp_all

-- No usable trace can terminate a generation twice, or terminate an
-- initially dead or borrowed generation. This does not depend on a ledger.
theorem retirements {s : State} {n : Nat} {xs : List Action} (ok : Valid s)
    (bound : n ≤ s.next) (pass : scan n s (xs.map Op.use)) :
    (retiredBy s xs).Nodup ∧
    ∀ o ∈ retiredBy s xs, n ≤ o ∧ (o < s.next → s.live o) := by
  induction xs generalizing s with
  | nil => simp [retiredBy]
  | cons a as ih =>
    simp only [List.map_cons,scan,Bool.and_eq_true] at pass
    have keep : protects n s (step s a) := frozen bound ok pass.1
    obtain ⟨uniq,all⟩ := ih keep.2.1 (Nat.le_trans bound keep.1) pass.2
    have prior (o) (h : o ∈ retiredBy (step s a) as) : n ≤ o ∧ (o < s.next → s.live o) := by
      obtain ⟨lo,live⟩ := all o h
      refine ⟨lo,fun old => ?_⟩
      cases hs : s.live o with
      | true => rfl
      | false =>
        have gone : (step s a).live o = false := (noRevival s o old hs [a]).2
        exact absurd (live (Nat.lt_of_lt_of_le old keep.1)) (by simp [gone])
    rw [retiredBy]
    split
    · rename_i endsNow
      have write : mutates a := by
        cases a <;> first | rfl | contradiction
      have allowedNow := pass.1
      simp [allowed,write] at allowedNow
      have ended : (step s a).live (s.slot (operand a)) = false := by
        exact (death (ok.1 _) allowedNow.1 [a]).mp (by simp [retiredBy,endsNow])
      have distinct : s.slot (operand a) ∉ retiredBy (step s a) as := by
        intro h
        have alive := (all _ h).2 (Nat.lt_of_lt_of_le (ok.1 _) keep.1)
        simp [ended] at alive
      refine ⟨List.nodup_cons.mpr ⟨distinct,uniq⟩,?_⟩
      intro o mem
      rcases List.mem_cons.mp mem with rfl|inTail
      · exact ⟨allowedNow.2, fun _ => allowedNow.1⟩
      · exact prior _ inTail
    · exact ⟨uniq,prior⟩

end Practical.Hardening.Execution
