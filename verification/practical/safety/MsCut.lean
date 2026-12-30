import MsLift

namespace Practical.Memory.Cut
open PartC Production Production.Standard Flow Vetting Practical.Verdicts
set_option autoImplicit false

-- The summary can distinguish arms at the same instruction. The cut
-- predicate covers whole states. It is only legal to stop a fragment
-- after proving a separate nonempty fragment at every marked state.
variable {m : Machine}
def link (q : Config m) (next : Config m → Prop) : Stop ⊕ Move m → Prop
  | .inl (.failed _) => False
  | .inl _ => True
  | .inr e => Lift.Permit q e ∧ next e.after

def walk (p : Probe.Plan m) (heads : Config m → Prop) : Nat → Config m → Prop
  | 0 => heads
  | n+1 => fun q =>
    link q (walk p heads n) (Path.action (m := m) q 0) ∧
    (p.fork q.2 → link q (walk p heads n) (Path.action (m := m) q 1))

structure Proof (m : Machine) where
  choices : Probe.Plan m
  first : Path.Start
  starts : (Reach.beginAt m first).isSome
  heads : Config m → Prop
  opened : ∀ q, Flow.Entry m q → ∃ n, walk choices heads n q
  repeatable : ∀ q, heads q → ∃ n, walk choices heads (n+1) q

def covered (p : Proof m) (q : Config m) := ∃ n, walk p.choices p.heads n q

theorem advance (p : Proof m) (q) (marked : covered p q) (i : Nat) :
    Reach.step m q.1 (covered p) (Path.action (m := m) q i) := by
  have segment : ∃ n, walk p.choices p.heads (n+1) q := by
    obtain ⟨n,w⟩ := marked
    cases n with
    | zero => exact p.repeatable _ w
    | succ n => exact ⟨n,w⟩
  obtain ⟨n,checks⟩ := segment
  rw [walk] at checks
  have here : link q (walk p.choices p.heads n) (Path.action (m := m) q i) := by
    rcases p.choices.covers q.2 i with one|⟨two,other⟩
    · unfold Path.action; rw [one]; exact checks.1
    · unfold Path.action; rw [other]; exact checks.2 two
  cases op : Path.action (m := m) q i with
  | inl stop =>
    rw [op] at here
    cases stop <;> exact here
  | inr e =>
    rw [op] at here
    exact ⟨Lift.allows here.1,n,here.2⟩

def region (p : Proof m) : Region.Local m :=
  ⟨p.first,p.starts,covered p,p.opened,advance p⟩

theorem allIterations (p : Proof m) : Safe (memory m) :=
  Region.unbounded (region p)

theorem joined (p : Proof m) {incoming : List (Config m)}
    (each : ∀ q ∈ incoming, covered p q) {q} (arm : q ∈ incoming) :
    Reach.entire m q := Reach.inductiveRegion (advance p) (each _ arm)

end Practical.Memory.Cut
