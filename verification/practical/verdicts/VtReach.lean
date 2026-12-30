import P3VetEvidence

namespace Practical.Verdicts.Reach
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

-- All path lengths. Failed modeling steps cannot be hidden by a
-- vacuous lack of attempted accesses. There is no analysis fuel here.
variable {m : Machine}

-- The same startup filter as Path.admitIff, exposed here for execution.
def beginAt (d : Machine) (s : Path.Start) :=
  if s.stdin.all (· < 256) then enter d (initial s.args s.stdin) else none

def step (m : Machine) (h : Heap) (again : Config m → Prop) : Stop ⊕ Move m → Prop
  | .inl (.failed _) => False
  | .inl _ => True
  | .inr e => passes h e.access ∧ again e.after

def depth (m : Machine) : Nat → Config m → Prop
  | 0,_ => True
  | n+1,q => ∀ i, step m q.1 (depth m n) (Path.action (m := m) q i)

def entire (m : Machine) (q : Config m) := ∀ n, depth m n q
def edge (m : Machine) (q : Config m) (i : Nat) :=
  step m q.1 (entire m) (Path.action (m := m) q i)

theorem map {h : Heap} {a b : Config m → Prop} {e}
    (yes : step m h a e) (lift : ∀ q, a q → b q) : step m h b e := by
  cases e with
  | inl s => cases s <;> exact yes
  | inr v => exact ⟨yes.1,lift _ yes.2⟩

theorem all {q} (each : ∀ i, edge m q i) : entire m q := by
  intro n
  cases n with
  | zero => trivial
  | succ d => exact fun i => map (each i) (fun _ h => h d)

theorem inductiveRegion {marked : Config m → Prop}
    (each : ∀ q, marked q → ∀ i, step m q.1 marked (Path.action (m := m) q i))
    {q} (hit : marked q) : entire m q := by
  intro n
  induction n generalizing q with
  | zero => trivial
  | succ n ih => exact fun i => map (each _ hit i) (fun _ yes => ih yes)

theorem access {q e} (ok : entire m q) (yes : Tried m q e) :
    passes q.1 e.access ∧ entire m e.after := by
  obtain ⟨i,hit⟩ := yes
  have atDepth : ∀ n, passes q.1 e.access ∧ depth m n e.after := by
    intro n
    have go := ok (n+1) i
    rw [Path.action,hit] at go
    exact go
  exact ⟨(atDepth 0).1,fun n => (atDepth n).2⟩

theorem safe {initial : Config m → Prop} (starts : ∃ q, initial q)
    (allInputs : ∀ q, initial q → entire m q) : Safe (fromStarts m initial) := by
  apply byInvariant (inv := entire m)
  refine ⟨starts,allInputs,?_⟩
  rintro q yes _ _ _ ⟨e,hit,rfl,rfl,rfl⟩
  obtain ⟨permitted,more⟩ := access yes hit
  exact ⟨passesIff.mp permitted,more⟩

-- A report can use an overapproximation for a positive result, but
-- a negative result must retrace actual successful steps from startup.
abbrev Point (m : Machine) := Config m × List Site
def actual (m : Machine) (p : Point m) := Vetting.Reach (memory m) p.1 p.2

def move (p : Point m) (e : Move m) : Point m := (e.after,p.2 ++ e.site.toList)

theorem advance {p e} (yes : actual m p) (hit : Tried m p.1 e)
    (pass : passes p.1.1 e.access) : actual m (move p e) :=
  .next (site := e.site) (op := e.access) yes ⟨e,hit,rfl,rfl,rfl⟩ (passesIff.mp pass)

theorem failed {p e} (yes : actual m p) (hit : Tried m p.1 e)
    {s a} (site : e.site = some s) (op : e.access = some a) (k : Path.identifiable a)
    (bad : permitted p.1.1 a = false) : Failure (memory m) (p.2 ++ [s]) :=
  ⟨_,_,_,_,_,p.2,yes,⟨e,hit,site,op,rfl⟩,Path.recognized.mp k,
    fun good => Bool.false_ne_true (bad.symm.trans (permittedIff.mpr good)),rfl,.refl _⟩

end Practical.Verdicts.Reach
