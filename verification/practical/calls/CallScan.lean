import P3GeneralFunctions
import P3GeneralLoanEvents

namespace Practical.Calls.Scan
open PartC Production Production.Standard Production.Standard.General History Safety
open Flow Lifetime History.SourcePlace.Calls.Replay
set_option autoImplicit false
variable {m : Machine}

structure Test (m : Machine) where
  fork : m.Control → Bool
  complete : ∀ s i, m.next s i = m.next s 0 ∨ fork s ∧ m.next s i = m.next s 1
  step : Config m → Move m → Bool
  result : Config m → List Value → Bool

def branch (p : Test m) (q : Config m) (more : Config m → Bool) (i : Nat) :=
  match perform m q.1 (m.next q.2 i) with
  | .inl (.returned vs) => p.result q vs
  | .inl (.trapped ..) => true
  | .inl _ => false
  | .inr e => p.step q e && more e.after

def all (p : Test m) : Nat → Config m → Bool
  | 0,_ => false
  | n+1,q => branch p q (all p n) 0 && (!p.fork q.2 || branch p q (all p n) 1)

variable {p : Test m} {q t : Config m} {n : Nat} {e : Move m} {l : Labels m}
    {xs : Safety.Trace}

theorem choices (ok : all p (n+1) q) (i : Nat) : branch p q (all p n) i := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  rcases p.complete q.2 i with h|⟨two,h⟩
  · unfold branch; rw [h]; exact left
  · unfold branch; rw [h]; simp only [two,Bool.not_true,Bool.false_or] at right; exact right

theorem attempted (ok : all p n q) (edge : Tried m q e) :
    p.step q e ∧ all p (n-1) e.after := by
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨i,hi⟩ := edge
    have check := choices ok i
    rw [branch,hi] at check
    exact Bool.and_eq_true_iff.mp check

theorem later (ok : all p n q) (ran : Safety.Recorded l q xs t) :
    ∃ fuel, all p fuel t := by
  induction ran generalizing n with
  | nil => exact ⟨_,ok⟩
  | cons hit _ _ ih => exact ih (attempted ok hit).2

theorem result (ok : all p n q) (ran : Safety.Recorded l q xs t) {i vs}
    (done : perform m t.1 (m.next t.2 i) = .inl (.returned vs)) :
    p.result t vs := by
  obtain ⟨fuel,here⟩ := later ok ran
  cases fuel with
  | zero => contradiction
  | succ j =>
    have check := choices here i
    rw [branch,done] at check
    exact check

-- Look through aliases on every prefix, including a path ending in a
-- trap. An expired authorization and a retired backing are distinct.
def header (p : Test m) (r : Ref) : Test m :=
  {p with step := fun _ e => (accessed e.access).all fun w =>
    !decide (sameAllocation w.base r), result := fun _ _ => true}

def valid (p : Test m) (n : Nat) (q : Config m) (seen : Bool) (a : AccessPath) :=
  Loans.available q.1 a || (seen && all (header p a.allocation.base) n q)

theorem argument {b : Functions.Body} {p : Test b.machine} {q : Config b.machine}
    {seen a} (ok : valid p n q seen a) : Functions.validArgument b q seen a.allocation ∧
    (a.current q.1 ∧ a.allocation.present q.1.shared ∨ seen ∧ Functions.untouched b q a.allocation.base) := by
  suffices h : a.current q.1 ∧ a.allocation.present q.1.shared ∨
      seen ∧ Functions.untouched b q a.allocation.base from
    ⟨h.imp And.right id,h⟩
  rcases Bool.or_eq_true_iff.mp ok with available|rest
  · exact .inl (Loans.live.mp available)
  obtain ⟨inspected,good⟩ := Bool.and_eq_true_iff.mp rest
  refine .inr ⟨inspected,?_⟩
  intro log last ran move edge w hit
  obtain ⟨_,here⟩ := later good ran
  have keep := (attempted here edge).1
  intro alias
  simp only [header,hit,Option.all,decide_eq_true alias,Bool.not_true] at keep
  contradiction

-- Fresh allocation and relocation both advance the generation supply.
def quiet (p : Test m) : Test m :=
  {p with step := fun s a => s.1.next == a.after.1.next, result := fun _ _ => true}

theorem generation (ok : all (quiet p) n q) (ran : Safety.Recorded l q xs t)
    (edge : Tried m t e) : t.1.next = e.after.1.next := by
  obtain ⟨_,here⟩ := later ok ran
  exact beq_iff_eq.mp (attempted here edge).1

end Practical.Calls.Scan
