import VtRights

namespace Practical.Verdicts.Region
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Rights
variable {m : Machine}

-- A single semantics for all structural alternatives. A joined row is
-- responsible for every concrete state it represents, not a witness
-- chosen by the successful arm.
def test (k : Method) (n : Notes) (h : Heap) (again : Config m → Bool) :
    Stop ⊕ Move m → Bool
  | .inl (.failed _) => false
  | .inl _ => true
  | .inr e => e.access.all (check k n h) && again e.after

def visit (p : Probe.Plan m) (k : Method) (q : Config m) (n : Notes)
    (again : Config m → Bool) :=
  let one := fun i => test k n q.1 again (Path.action (m := m) q i)
  one 0 && (!p.fork q.2 || one 1)

theorem legalStep {k n h e} {b : Config m → Bool} (pass : test k n h b e) :
    Reach.step m h (fun q => b q) e := by
  cases e with
  | inl a => cases a <;> first | trivial | contradiction
  | inr a =>
    obtain ⟨ok,next⟩ := Bool.and_eq_true_iff.mp pass
    refine ⟨passesIff.mpr ?_,next⟩
    rintro op hit
    change a.access.all _ = true at ok
    rw [hit] at ok
    exact permittedAt ok

theorem everyChoice {p : Probe.Plan m} {k q n b} (ok : visit p k q n b) (i : Nat) :
    Reach.step m q.1 (fun x => b x) (Path.action (m := m) q i) := by
  obtain ⟨zero,one⟩ := Bool.and_eq_true_iff.mp ok
  rcases p.covers q.2 i with eq|⟨fork,eq⟩
  · unfold Path.action; rw [eq]; exact legalStep zero
  · unfold Path.action; rw [eq]
    simp only [fork,Bool.not_true,Bool.false_or] at one
    exact legalStep one

-- Symbolic regions can represent infinitely many configurations.
-- This is the *local* proof interface. The independent induction
-- discharges arbitrary path lengths and all admitted starts.
structure Local (m : Machine) where
  start : Path.Start
  admitted : (Reach.beginAt m start).isSome
  mark : Config m → Prop
  entry : ∀ q, Entry m q → mark q
  next : ∀ q, mark q → ∀ i, Reach.step m q.1 mark (Path.action (m := m) q i)

theorem unbounded (proof : Local m) : Safe (memory m) := by
  obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp proof.admitted
  exact Reach.safe ⟨q,_,_,Path.admitIff.mp hit⟩
    (fun _ entry => Reach.inductiveRegion proof.next (proof.entry _ entry))

structure Symbolic (m : Machine) where
  plan : Probe.Plan m
  method : Method
  first : Path.Start
  starts : (Reach.beginAt m first).isSome
  cover : Config m → Bool
  enters : ∀ q, Entry m q → cover q
  rows : ∀ q, cover q → ∃ n, visit plan method q n cover

def localOf (s : Symbolic m) : Local m where
  start := s.first
  admitted := s.starts
  mark := fun q => s.cover q
  entry := s.enters
  next q hit i := by
    obtain ⟨_,yes⟩ := s.rows q hit
    exact everyChoice yes i

theorem allLengths (s : Symbolic m) : Safe (memory m) := unbounded (localOf s)

end Practical.Verdicts.Region
