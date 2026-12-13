/-
A second interpretation of the resolved buffer instructions. An allocation
has a fresh logical generation even if an allocator reuses a physical address.
A path chooses one origin. The borrow analysis may represent many such paths.
-/
import VetSource
import VetOwnership

namespace VetGenerations

structure Header where
  root : Nat
  owner : Bool
  deriving DecidableEq

def Header.loan (v : Header) : Header := { v with owner := false }

structure State where
  slots : List (Nat × Header) := []
  live : List Bool := []
  deriving DecidableEq

def State.get (s : State) (x : Nat) := s.slots.lookup x
def State.put (s : State) (x : Nat) (v : Header) : State := {s with slots := (x,v)::s.slots}
def State.hide (s : State) (x : Nat) : State :=
  {s with slots := s.slots.filter (fun item => item.1 != x)}
def State.alive (s : State) (n : Nat) := s.live[n]?.getD false
def State.fresh (s : State) (x : Nat) : State :=
  ⟨(x,⟨s.live.length,true⟩)::s.slots, s.live ++ [true]⟩
def State.drop (s : State) (n : Nat) : State := {s with live := s.live.set n false}

theorem allocated (s : State) (x : Nat) :
    let n := s.live.length
    s.alive n = false ∧ (s.fresh x).alive n ∧
    (s.fresh x).get x = some ⟨n,true⟩ ∧
    ∀ i, i < n → (s.fresh x).alive i = s.alive i := by
  simp [State.fresh, State.alive, State.get]
  intro i old
  simp [List.getElem?_append_left old]

theorem dropped (s : State) (i j : Nat) :
    (s.drop i).alive j = VetOwnership.retire s.alive i j := by
  by_cases h : j = i
  · subst j
    by_cases inside : i < s.live.length
    · simp [State.alive, State.drop, VetOwnership.retire, List.getElem?_set_self inside]
    · simp [State.alive, State.drop, VetOwnership.retire, Nat.le_of_not_gt inside]
  · simp [State.alive, State.drop, VetOwnership.retire, h, List.getElem?_set_ne (Ne.symm h)]

-- A move ends the old generation and installs a new identity in the
-- destination. No physical copy is implied. Only this name is rebound.
def move (s : State) (v : Header) (dst : Nat) : State := (s.drop v.root).fresh dst

theorem move_expires_aliases (s : State) (v : Header) (dst : Nat)
    (owned : v.owner) (live : s.alive v.root) :
    (move s v dst).alive v.root = false ∧
    (move s v dst).get dst = some ⟨s.live.length,v.owner⟩ ∧
    (move s v dst).alive s.live.length ∧
    ∀ x, x ≠ dst → (move s v dst).get x = s.get x := by
  have old : v.root < s.live.length := by
    apply Nat.lt_of_not_ge; intro h
    simp [State.alive, h] at live
  obtain ⟨_, alive, get, kept⟩ := allocated (s.drop v.root) dst
  have len : (s.drop v.root).live.length = s.live.length := by simp [State.drop]
  rw [len] at alive get kept
  refine ⟨?_, by simpa [move, owned] using get, alive, ?_⟩
  · rw [move, kept _ old, dropped]
    simp [VetOwnership.retire]
  · intro x ne
    simp [State.get, move, State.fresh, State.drop, List.lookup, beq_eq_false_iff_ne.mpr ne]

-- Relate the production loan test to any concrete choice of source.
def Allows (s : State) (v : Header) (consume : Bool) : Prop :=
  s.alive v.root ∧ (consume = true → v.owner = true)

theorem path_covered (s : State) (v : Header) (loan : VetOwnership.View)
    (root : v.root ∈ loan.roots) (whole : loan.whole → v.owner)
    (ok : VetOwnership.permitted s.alive loan consume) : Allows s v consume := by
  obtain ⟨h, _, own⟩ := VetOwnership.all_origins ok root
  exact ⟨h, whole ∘ own⟩

def required (a : VetSource.Action) (s : State) : Prop :=
  match a with
  | .make _ n => n > 0
  | .copy _ x | .slice _ x _ _ | .touch x _ => ∃ v, s.get x = some v ∧ Allows s v false
  | .free x => ∃ v, s.get x = some v ∧ Allows s v true

def use (s : State) (x : Nat) (consume : Bool) (k : Header → State) : Option State := do
  let v ← s.get x
  guard (VetOwnership.admit (s.alive v.root) false consume v.owner)
  return k v

-- A bounds trap can only shorten a trace. This interpretation deliberately
-- checks the continuation even when the extent proof can show it traps.
def applyOp (a : VetSource.Action) (s : State) : Option State :=
  match a with
  | .make x n => if n > 0 then some (s.fresh x) else none
  | .copy x y => use s y false (s.put x)
  | .slice x y _ _ => use s y false (fun v => s.put x v.loan)
  | .touch x _ => use s x false (fun _ => s)
  | .free x => use s x true (fun v => s.drop v.root)

theorem use_exact (s : State) (x : Nat) (consume : Bool) (k : Header → State) :
    (use s x consume k).isSome ↔ ∃ v, s.get x = some v ∧ Allows s v consume := by
  cases h : s.get x with
  | none => simp [use,h]
  | some v =>
    cases c : s.alive v.root <;> cases w : v.owner <;> cases consume <;>
      simp [use, h, VetOwnership.admit, Allows, c, w, guard]

theorem access_exact (a : VetSource.Action) (s : State) :
    (applyOp a s).isSome ↔ required a s := by
  cases a <;> simp [required, applyOp, use_exact]

theorem loan_never_releases (s : State) (v : Header) (x : Nat) :
    applyOp (.free x) (s.put x v.loan) = none := by
  simp [applyOp, use, State.get, State.put, Header.loan, VetOwnership.admit, guard]

theorem release_expires (s t : State) (x : Nat) (v : Header)
    (slot : s.get x = some v) (ok : applyOp (.free x) s = some t) :
    v.owner ∧ s.alive v.root ∧ t.alive v.root = false ∧
    ∀ i, i ≠ v.root → t.alive i = s.alive i := by
  have req := (access_exact (.free x) s).mp (by simp [ok])
  simp [required, slot, Allows] at req
  simp [applyOp, use, slot, VetOwnership.admit, req, guard] at ok
  subst t
  exact ⟨req.2, req.1, by simp [dropped,VetOwnership.retire],
    fun i ne => by simp [dropped,VetOwnership.retire,ne]⟩

end VetGenerations
