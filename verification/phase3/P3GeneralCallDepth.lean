import P3GeneralActivation
import P3GeneralExecution

/- Caller frames are anonymous. Relative depth identifies the first
   return to a particular caller even when the same call is recursive.
   Deferred work and first-use constant images are ordinary stack frames,
   never call boundaries. -/
namespace Production.Standard.General.Agreement.Activation.Stack
open PartC Control
set_option autoImplicit false
variable {α : Type} {p : Project α}

def depth : List (Control.Frame α) → Nat
  | [] => 0
  | .caller::fs => depth fs + 1
  | _::fs => depth fs

theorem image (fs : List (Control.Frame α)) (key raw w) :
    depth (fs ++ [.image key raw w]) = depth fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [depth,ih]

def exiting (d : Nat) : State α → Option (List α)
  | ⟨.finish (.normal xs),.caller::fs,_⟩
  | ⟨.finish (.ret _ xs),.caller::fs,_⟩ =>
    if depth fs = d then some xs else none
  | _ => none

theorem unwind {h fs n exit d} {e : Flow.Move p.machine}
    (above : d < depth fs)
    (miss : exiting d ⟨.finish exit,fs,n⟩ = none)
    (move : Flow.perform p.machine h (resume p.encode exit fs n) = .inr e) :
    d < depth (α := α) e.after.2.stack := by
  cases fs with
  | nil => exact (Nat.not_lt_zero d above).elim
  | cons frame stack =>
    cases frame with
    | caller =>
      change d < depth stack + 1 at above
      cases exit <;> cases move
      all_goals
        simp [exiting] at miss
        change d < depth stack
        omega
    | temporary ds =>
      change d < depth stack at above
      cases ds <;> cases move <;> exact above
    | iteration label body post =>
      change d < depth stack at above
      cases exit <;> simp only [resume] at move
      all_goals try split at move
      all_goals cases move; exact above
    | _ => cases exit <;> cases move <;> exact above

private theorem sameDepth {fs tail : List (Control.Frame α)} {drop : Term α}
    (hit : postpone drop fs = some tail) : depth tail = depth fs := by
  induction fs generalizing tail with
  | nil => contradiction
  | cons f fs ih =>
    cases f <;> simp [postpone] at hit
    case temporary => subst tail; rfl
    all_goals
      obtain ⟨suffix,ok,rfl⟩ := hit
      exact ih (tail := suffix) ok

-- One transition from strictly inside the activation cannot cross
-- the boundary except at its own ordinary return.
theorem inside {d} {q : Flow.Config p.machine} {e : Flow.Move p.machine}
    (above : d < depth (α := α) q.2.stack)
    (miss : exiting (α := α) d q.2 = none) (move : Flow.Tried p.machine q e) :
    d < depth (α := α) e.after.2.stack := by
  obtain ⟨h,s⟩ := q
  change Control.State α at s
  obtain ⟨t,fs,n⟩ := s
  change d < depth fs at above
  obtain ⟨i,move⟩ := move
  change Flow.perform p.machine h (step p.table p.encode ⟨t,fs,n⟩ i) = .inr e at move
  cases t with
  | finish exit => exact unwind (exit := exit) (n := n) above miss move
  | action inst | located _ inst =>
    cases inst with
    | stop why => cases why <;> cases move
    | _ => cases move; exact above
  | call key site args =>
    simp only [step] at move
    split at move
    · contradiction
    · cases move; exact Nat.lt_succ_of_lt above
  | onFinish drop =>
    simp only [step] at move
    split at move
    · rename_i tail ok
      cases move
      change d < depth tail
      rwa [sameDepth ok]
    · contradiction
  | readOnly key raw use =>
    simp only [step] at move
    split at move
    · cases move
      change d < depth (fs ++ [.image key raw (claim h n 0 raw).1])
      rwa [image]
    · split at move
      · cases move; exact above
      · contradiction
  | _ => cases move; exact above

-- The matching exit necessarily performs one silent return. The
-- continuation starts with the values captured after all user defers.
theorem pop (p : Project α) {d fs n term values}
    (hit : exiting (α := α) d ⟨term,fs,n⟩ = some values) :
    depth fs = d+1 ∧ ∃ tail, depth tail = d ∧
      ∀ i, step p.table p.encode ⟨term,fs,n⟩ i =
        .advance none none ⟨Control.values values,tail,n⟩ := by
  cases term <;> first | contradiction | skip
  case finish exit =>
    cases fs with
    | nil => cases exit <;> contradiction
    | cons frame tail =>
      cases frame <;> cases exit <;> simp [exiting] at hit
      all_goals
        obtain ⟨rfl,rfl⟩ := hit
        exact ⟨rfl,tail,rfl,fun _ => rfl⟩

end Production.Standard.General.Agreement.Activation.Stack
