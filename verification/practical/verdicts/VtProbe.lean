import VtReach

namespace Practical.Verdicts.Probe
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Reach
variable {m : Machine}

-- A branching annotation can restrict the representative choices only
-- with a proof about this machine's actual next instruction.
structure Plan (m : Machine) where
  fork : m.Control → Bool
  covers : ∀ s n, m.next s n = m.next s 0 ∨ fork s ∧ m.next s n = m.next s 1

theorem both {plan : Plan m} {q} (zero : edge m q 0)
    (one : plan.fork q.2 → edge m q 1) : entire m q := by
  apply Reach.all
  intro i
  rcases plan.covers q.2 i with eq|⟨fork,eq⟩
  · unfold edge Path.action; rw [eq]; exact zero
  · unfold edge Path.action; rw [eq]; exact one fork

inductive Task (m : Machine) where
  | roots (starts : List (Point m))
  | arm (p : Point m) (pick left : Nat)

def needed : Task m → Prop
  | .roots starts => ∀ p ∈ starts, entire m p.1
  | .arm p i _ => edge m p.1 i

def valid : Task m → Prop
  | .roots starts => ∀ p ∈ starts, actual m p
  | .arm p .. => actual m p

inductive Result (m : Machine) where
  | ended
  | branch (a b : Task m)
  | gap (why : Native.Reason)
  | fault (trace : List Site)

def sound (target : Prop) : Result m → Prop
  | .ended => target
  | .branch a b => valid a ∧ valid b ∧ (needed a → needed b → target)
  | .gap _ => True
  | .fault tr => Failure (memory m) tr

theorem weaken {a b : Prop} {r : Result m} (h : sound a r) (f : a → b) : sound b r := by
  cases r with
  | ended => exact f h
  | branch _ _ => exact ⟨h.1,h.2.1,fun l r => f (h.2.2 l r)⟩
  | _ => exact h

def failAt (p : Point m) (e : Move m) : Result m :=
  match e.site,e.access with
  | some site, some a =>
    if Path.identifiable a then .fault (p.2 ++ [site])
    else .gap ("Unknown memory effect",some site)
  | _,_ => .gap ("Missing source location or operation",e.site)

def take (p : Point m) (i : Nat) (more : Point m → Result m) : Result m :=
  match Path.action (m := m) p.1 i with
  | .inl (.failed _) => .gap ("Unresolved operation",none)
  | .inl _ => .ended
  | .inr e => if passes p.1.1 e.access then more (move p e) else failAt p e

theorem failClosed {p : Point m} {e} (seen : actual m p) (hit : Tried m p.1 e)
    (bad : ¬passes p.1.1 e.access) (target : Prop) : sound target (failAt p e) := by
  unfold failAt
  split
  · rename_i s a site op
    split
    · rename_i k
      exact Reach.failed seen hit site op k (by simpa [op,passes] using bad)
    · trivial
  · trivial

theorem selected {p : Point m} {i} {more : Point m → Result m}
    (seen : actual m p) (ok : ∀ b, actual m b → sound (entire m b.1) (more b)) :
    sound (edge m p.1 i) (take p i more) := by
  unfold take edge
  cases action : Path.action (m := m) p.1 i with
  | inl stop => cases stop <;> trivial
  | inr e =>
    have hit : Tried m p.1 e := ⟨i,action⟩
    dsimp only
    split
    · rename_i pass
      exact weaken (ok _ (advance seen hit pass)) (fun next => ⟨pass,next⟩)
    · exact failClosed seen hit (by assumption) _

-- Fork before consuming either edge. Propagate the remaining step
-- count to each arm. No path gets a fresh budget at a join.
def limit := 16384
def blocked : Result m := .gap ("Execution step limit",none)

def linear (plan : Plan m) : Nat → Point m → Result m
  | 0,_ => blocked
  | n+1,p =>
    if plan.fork p.1.2 then .branch (.arm p 1 n) (.arm p 0 n)
    else take p 0 (linear plan n)

theorem segment (plan : Plan m) (n : Nat) (p : Point m) (seen : actual m p) :
    sound (entire m p.1) (linear plan n p) := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    rw [linear]
    split
    · exact ⟨seen,seen,fun one zero => both (plan := plan) zero (fun _ => one)⟩
    · rename_i no
      exact weaken (selected seen ih) (fun z => both (plan := plan) z (fun h => (no h).elim))

def probe (plan : Plan m) (steps : Nat) : Task m → Result m
  | .roots [] => .gap ("Missing executable startup",none)
  | .roots [p] => linear plan (min limit steps) p
  | .roots (p::q::xs) => .branch (.roots [p]) (.roots (q::xs))
  | .arm p n left => take p n (linear plan left)

theorem inspected (plan : Plan m) (steps : Nat) {t : Task m} (hit : valid t) :
    sound (needed t) (probe plan steps t) := by
  cases t with
  | arm p i n => exact selected hit (segment plan n)
  | roots xs =>
    match xs with
    | [] => trivial
    | [p] =>
      have fact : actual m p := hit p (by simp)
      exact weaken (segment plan _ _ fact) (by simp [needed])
    | p::q::xs =>
      exact ⟨by simpa [valid] using (show actual m p from hit p (by simp)),
        fun y h => hit y (.tail _ h),by
          intro a b y mem
          rcases List.mem_cons.mp mem with eq|more
          · exact a _ (by simp [eq])
          · exact b _ more⟩

end Practical.Verdicts.Probe
