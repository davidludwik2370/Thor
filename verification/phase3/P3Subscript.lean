import P3Types

/- Signed sequence subscripts on the mathematical length of the
   captured header. Locations and sizes in Window use bytes. -/
namespace Production.Standard.Calls
open PartC
set_option autoImplicit false

inductive Subscript where
  | item
  | range (lower upper : Bool)
  deriving DecidableEq

def Subscript.arity : Subscript → Nat
  | .item => 1
  | .range lo hi => lo.toNat + hi.toNat

def position (length : Nat) (i : Int) : Int :=
  if i < 0 then (length : Int) + i else i

def segment (w : Window) (lo hi : Int) : Option Window :=
  if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (w.size / 8 : Nat) then
    w.project (lo.toNat * 8) ((hi - lo).toNat * 8) w.mutable
  else none

-- The bounds have already been evaluated in source order. Missing
-- endpoints have no expression and cannot contribute an effect.
def selectWindow (w : Window) (form : Subscript) (args : List Int) : Option Window :=
  let n := w.size / 8
  match form,args with
  | .item,[i] => let start := position n i; segment w start (start+1)
  | .range true true,[i,j] => segment w (position n i) (position n j)
  | .range true false,[i] => segment w (position n i) n
  | .range false true,[j] => segment w 0 (position n j)
  | .range false false,[] => segment w 0 n
  | _,_ => none

-- All operands have already run. In a migrated file, negative native
-- indices fail before dereference. On nonnegative inputs the two
-- conventions agree, including missing endpoints and empty intervals.
def checkedWindow (odin : Bool) (w : Window) (form : Subscript) (args : List Int) :=
  if odin && args.any (· < 0) then none else selectWindow w form args

theorem nativeNegative {args : List Int} {v} (mem : v ∈ args) (neg : v < 0)
    (w form) : checkedWindow true w form args = none := by
  have yes : args.any (· < 0) := List.any_eq_true.mpr ⟨v,mem,by simp [neg]⟩
  simp [checkedWindow,yes]

theorem validSegment {w : Window} {lo hi : Int} :
    (segment w lo hi).isSome ↔ 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (w.size / 8 : Nat) := by
  unfold segment
  split
  · rename_i bounds
    have fits : lo.toNat * 8 + (hi - lo).toNat * 8 ≤ w.size := by omega
    apply iff_of_true _ bounds
    simp [Window.project,fits]
  · simp_all

theorem signedElement (w : Window) (i : Int) :
    (selectWindow w .item [i]).isSome ↔
      -((w.size / 8 : Nat) : Int) ≤ i ∧ i < (w.size / 8 : Nat) := by
  simp only [selectWindow,validSegment,position]
  split <;> omega

theorem nativeElement (w : Window) (i : Int) :
    (checkedWindow true w .item [i]).isSome ↔ 0 ≤ i ∧ i < (w.size / 8 : Nat) := by
  by_cases lt : i < 0
  · rw [nativeNegative List.mem_cons_self lt]
    simp [Int.not_le.mpr lt]
  · simp [checkedWindow,lt,signedElement]
    omega

theorem endpoints (w : Window) (i j : Int) :
    (selectWindow w (.range true true) [i,j]).isSome ↔
      let n := w.size / 8
      0 ≤ position n i ∧ position n i ≤ position n j ∧ position n j ≤ (n : Int) :=
  validSegment

theorem selectedBounds {w sub args v}
    (hit : selectWindow w sub args = some v) :
    sameAllocation v.base w.base ∧ v.owner = none ∧ v.mutable = w.mutable ∧
    w.base.offset ≤ v.base.offset ∧ v.base.offset + v.size ≤ w.base.offset + w.size := by
  have projected {i j} (ok : segment w i j = some v) :
      sameAllocation v.base w.base ∧ v.owner = none ∧ v.mutable = w.mutable ∧
      w.base.offset ≤ v.base.offset ∧ v.base.offset + v.size ≤ w.base.offset + w.size := by
    unfold segment at ok
    split at ok
    · obtain ⟨same,own,_,low,high⟩ := cannotAmplify ok
      refine ⟨same,own,?_,low,high⟩
      unfold Window.project at ok
      split at ok <;> cases ok
      rfl
    · contradiction
  unfold selectWindow at hit
  dsimp only at hit
  split at hit <;> first | exact projected hit | contradiction

end Production.Standard.Calls
