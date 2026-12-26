import P3DecisionTrace

namespace Production.Standard.Calls.Iteration
open PartC Flow Production.Standard.Calls.Decision
set_option autoImplicit false
set_option maxHeartbeats 1800000

-- The mathematical successor exists on every advancing path. The
-- inclusive terminal visit never needs a successor.
theorem increment (x limit : BitVec 64) (advance : x.slt limit = true) :
    (x + 1).toInt = x.toInt + 1 := by
  have hi := BitVec.toInt_lt (x := limit)
  have lo := BitVec.le_toInt x
  rw [BitVec.slt_iff_toInt_lt] at advance
  rw [BitVec.toInt_add, Int.bmod_eq_iff (by decide)]
  have one : (1 : BitVec 64).toInt = 1 := by decide
  rw [one, Int.sub_self]
  exact ⟨by omega, by omega, Int.dvd_zero _⟩

theorem admitted (bits : Nat) (fits : bits < 63) (x : BitVec 64) :
    x.slt (BitVec.ofNat 64 (2^bits)) = true ↔ x.toInt < (2^bits : Nat) := by
  have h : (2:Nat)^bits < 2^63 := Nat.pow_lt_pow_right (by decide) fits
  rw [BitVec.slt_iff_toInt_lt,BitVec.toInt_ofNat']
  have small : ∀ k : Nat, k < 2^63 → (k : Int).bmod (2^64) = k := by
    intro k hk
    rw [Int.bmod_eq_iff (by decide), Int.sub_self]
    exact ⟨by omega,by omega,Int.dvd_zero _⟩
  rw [small _ h]

theorem wide (bits : Nat) (wide : 63 ≤ bits) (x : BitVec 64) :
    x.toInt < (2^bits : Nat) := by
  have h := Nat.pow_le_pow_right (n := 2) (by decide) wide
  have hi := BitVec.toInt_lt (x := x)
  omega

-- Every abandoned lexical scope keeps its pending actions in exactly
-- their original order. Discarded work cannot skip an outer release.
theorem deferred (p : Site) (again : Bool) (before after : List Scope)
    (go : jumpTo p again before = some after) :
    after.map Scope.cleanup = before.map Scope.cleanup := by
  induction before generalizing after with
  | nil => simp [jumpTo] at go
  | cons a more ih =>
    cases found : destination p again a.todo with
    | some dest =>
      simp [jumpTo,found] at go
      subst after
      rfl
    | none =>
      cases h : jumpTo p again more with
      | none => simp [jumpTo,found,h] at go
      | some next =>
        simp [jumpTo,found,h] at go
        subst after
        simp [ih _ h]

variable (p : Site) (test body rest : List Step) (pending : List (Site × Site)) (outer : List Scope)
theorem breaking :
    jumpTo p false (⟨.loop p test body::rest,pending⟩::outer) = some (⟨rest,pending⟩::outer) := by
  simp [jumpTo,destination]

theorem continuing :
    jumpTo p true (⟨.loop p test body::rest,pending⟩::outer) =
      some (⟨.loop p test body::rest,pending⟩::outer) := by
  simp [jumpTo,destination]

theorem exitSwitch :
    jumpTo p false (⟨.finishSwitch p::rest,pending⟩::outer) =
      some (⟨rest,pending⟩::outer) := by
  simp [jumpTo,destination]

theorem acrossSwitch (q : Site) (skipped : List Step) (inside : List (Site × Site)) :
    jumpTo p true (⟨.finishSwitch q::skipped,inside⟩::⟨.loop p test body::rest,pending⟩::outer) =
      some (⟨[],inside⟩::⟨.loop p test body::rest,pending⟩::outer) := by
  simp [jumpTo,destination]

-- A stopped inclusive loop has a pending condition with an effectful
-- continuation. Skip the entire upper operand and resume the parent.
theorem finalTest (fs : Package) (f : Frame) (saved : List Frame)
    (rhs : List Step) (vs : List Datum) :
    Quiet fs
      (atCode f saved outer (.short false rhs::.again p test body::rest) (.flag false::vs))
      (atCode f saved outer rest vs) := by
  exact .hop rfl (.hop rfl (.same _))

-- A successful test opens a fresh cleanup list, retaining the complete
-- test for the next visit, rather than reusing the upper result.
theorem reached (fs : Package) (f : Frame) (saved : List Frame) (vs : List Datum) :
    Quiet fs
      (atCode f saved outer (.again p test body::rest) (.flag true::vs))
      (atCode f saved (⟨.loop p test body::rest,[]⟩::outer) body vs) := by
  exact .hop rfl (.same _)

-- Start at any actual visit. For a narrowing binder this is a real
-- path of the shared machine, before the element load or user code.
def checked (f : Frame) (saved : List Frame) (outer : List Scope)
    (ty : Site) (more : List Step) (fits : Bool) :=
  atCode f saved (⟨more,[]⟩::outer) (if fits then [] else [.abort ty (.panic overflow)]) []

theorem beforeBinding (fs : Package) (f : Frame) (saved : List Frame) (more : List Step)
    (cursor ty : Site) (bits : Nat) (small : bits < 63) (x : BitVec 64)
    (atIndex : f.cells.lookup cursor = some (.number x)) :
    Quiet fs (atCode f saved outer (gate cursor ty bits ++ more) [])
      (checked f saved outer ty more (decide (x.toInt < (2^bits : Nat)))) := by
  have compare : decide (x.toInt < (2^bits : Nat)) = x.slt (BitVec.ofNat 64 (2^bits)) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    exact (admitted bits small x).symm
  rw [compare,gate,ite_eq_left small]
  refine .hop (p := none)
    (t := atCode f saved outer
      (.push (.number (BitVec.ofNat 64 (2^bits)))::.binary .lt::
        .branch ty [] [.abort ty (.panic overflow)]::more) [.number x]) ?_ ?_
  · simp [next?,advance,atCode,atIndex]
  · exact .hop rfl (.hop rfl (.hop rfl (.same _)))

theorem halted (fs : Package) (f : Frame) (saved : List Frame)
    (ty : Site) (more : List Step) :
    next? fs (checked f saved outer ty more false) = some (.stop (.trapped ty overflow)) := rfl

theorem proceed (fs : Package) (f : Frame) (saved : List Frame)
    (ty : Site) (more : List Step) :
    Quiet fs (checked f saved outer ty more true) (atCode f saved outer more []) :=
  .hop rfl (.same _)

end Production.Standard.Calls.Iteration
