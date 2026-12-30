import VtProbe
import P3VetQueue

namespace Practical.Verdicts.Queue
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Probe Native Vetting.Replay
variable {m : Machine}

structure Log where
  visits : List Native.Visit
  answer : Finish
  reason : Option Native.Reason

def push (v : Native.Visit) (l : Log) := {l with visits := v::l.visits}

-- Pending obligations are actual starting states or both continuations
-- of the current branch. A blocked path is sticky, but the rest of the
-- queue is still eligible to produce an independent failure witness.
def run (p : Plan m) (steps : Nat) :
    Nat → List (Task m) → Option Native.Reason → Log
  | _,[],none => ⟨[],.exhausted,none⟩
  | _,[],some reason => ⟨[],.unresolved,some reason⟩
  | 0,_::_,_ => ⟨[.budget],.unresolved,some ("Pending execution at path limit",none)⟩
  | fuel+1,t::ts,g =>
    match probe p steps t with
    | .ended => push .ended (run p steps fuel ts g)
    | .gap why => push .blocked (run p steps fuel ts (some why))
    | .branch a b => push .fork (run p steps fuel (a::b::ts) g)
    | .fault tr => ⟨[.violation tr],.witnessed tr,g⟩

def obligations (xs : List (Task m)) := ∀ t ∈ xs, needed t
def present (xs : List (Task m)) := ∀ t ∈ xs, valid t
def entails (m : Machine) (goal : Prop) : Finish → Prop
  | .exhausted => goal
  | .witnessed tr => Failure (memory m) tr
  | .invariant => False
  | .unresolved => True

theorem lift {a b : Prop} {f} (ok : entails m a f) (more : a → b) :
    entails m b f := by
  cases f with
  | exhausted => exact more ok
  | _ => exact ok

variable {p : Plan m} {n fuel : Nat} {ts : List (Task m)} {g : Option Native.Reason}

theorem blocked (plan : Plan m) (steps k : Nat) (todo : List (Task m)) (gap : Native.Reason) :
    (run plan steps k todo (some gap)).answer ≠ .exhausted := by
  induction k generalizing todo gap with
  | zero => cases todo <;> simp [run]
  | succ k ih =>
    cases todo with
    | nil => simp [run]
    | cons t ts =>
      rw [run]
      split <;> simp only [push] <;> first | exact ih _ _ | exact fun h => nomatch h

theorem meaning (ok : present ts) :
    entails m (obligations ts) (run p n fuel ts g).answer := by
  induction fuel generalizing ts g with
  | zero =>
    cases ts <;> cases g <;> simp [entails,run,obligations]
  | succ k ih =>
    cases ts with
    | nil => cases g <;> simp [entails,run,obligations]
    | cons t ts =>
      have left : present ts := fun _ hit => ok _ (.tail _ hit)
      have good := inspected p n (ok t (.head _))
      rw [run]
      cases eq : probe p n t <;> rw [eq] at good
      · exact lift (ih (g := g) left) (fun more u h =>
          (List.mem_cons.mp h).elim (fun e => e.symm ▸ good) (more u))
      · rename_i a b
        have next : present (a::b::ts) := by
          simpa only [present,List.forall_mem_cons] using
            (show valid a ∧ valid b ∧ present ts from ⟨good.1,good.2.1,left⟩)
        apply lift (ih (g := g) next)
        simp only [obligations,List.forall_mem_cons]
        exact fun ⟨ha,hb,rest⟩ => ⟨good.2.2 ha hb,rest⟩
      · rename_i why
        -- Exhaustion after a gap is ruled out by replay below.
        have later := ih (g := some why) left
        have no : (run p n k ts (some why)).answer ≠ .exhausted := by
          exact blocked p n k ts why
        cases h : (run p n k ts (some why)).answer <;>
          simp only [push,h] <;> first | exact (no h).elim | rw [h] at later; exact later
      · exact good

theorem replay (ok : present ts) :
    visit ts.length fuel g.isSome (run p n fuel ts g).visits =
      some (run p n fuel ts g).answer := by
  induction fuel generalizing ts g with
  | zero => cases ts <;> cases g <;> simp [run,visit]
  | succ k ih =>
    cases ts with
    | nil => cases g <;> simp [run,visit]
    | cons t ts =>
      have yes := inspected p n (ok t (.head _))
      have left : present ts := fun _ hit => ok _ (.tail _ hit)
      rw [run]
      cases eq : probe p n t <;> rw [eq] at yes
      · exact ih (g := g) left
      · rename_i a b
        have next : present (a::b::ts) := by
          simp only [present,List.forall_mem_cons]
          exact ⟨yes.1,yes.2.1,left⟩
        exact ih (g := g) next
      · rename_i why
        exact ih (g := some why) left
      · rename_i tr
        cases tr with
        | nil => exact (noEmpty yes).elim
        | cons => rfl

theorem reason (openPath : (run p n fuel ts g).answer = .unresolved) :
    (run p n fuel ts g).reason.isSome := by
  induction fuel generalizing ts g with
  | zero => cases ts <;> cases g <;> simp_all [run]
  | succ k ih =>
    cases ts with
    | nil => cases g <;> simp_all [run]
    | cons t ts =>
      rw [run] at openPath ⊢
      cases eq : probe p n t <;> simp only [eq,push] at openPath ⊢ <;> first | exact ih openPath | contradiction

-- The checker also works for smaller test budgets. None can exceed
-- the production limit when the public entry is used.
def review (p : Plan m) (steps : Nat) (starts : List (Reach.Point m)) :=
  run p steps pathLimit [.roots starts] none

theorem exactVisits {starts} (ok : valid (Task.roots (m := m) starts)) :
    visit 1 pathLimit false (review p n starts).visits = some (review p n starts).answer :=
  replay (ts := [.roots starts]) (g := none) (by simpa [present])

theorem capped {starts} (ok : valid (Task.roots (m := m) starts))
    (done : (review p n starts).answer = .exhausted) :
    (review p n starts).visits.length ≤ 32 ∧
      (review p n starts).visits.count .ended = 1 + (review p n starts).visits.count .fork := by
  have pass := (exactVisits (p := p) (n := n) ok).trans (congrArg some done)
  exact ⟨(exactQueue pass).2.1,(exactQueue pass).2.2.count⟩

end Practical.Verdicts.Queue
