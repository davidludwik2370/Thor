import P3CallSteps

/- A source item denotes one address. Evaluation of the address is
   independent of how an enclosing context uses it. -/
namespace Production.Standard.Calls
open PartC
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ItemPlace
variable {c : Check} {read : List Node → Option Expr} {p : Site}
  {subject key : List Node} {base operand : Expr} {d : ItemPlace}

-- No success on an unrecognized key, or on an expression with a
-- convertible representation but the wrong type.
theorem formed {header} :
    itemPlace c read p header key = some d ↔
      ∃ k, read key = some k ∧ k.ty = some .int ∧
        d = ⟨p,header,k.code,c.indexPolicy p key⟩ := by
  cases h : read key with
  | none => simp [itemPlace,argumentIndex,h]
  | some x =>
    by_cases ty : x.ty = some .int
    · simp [itemPlace,argumentIndex,h,ty,guard,eq_comm (a := d)]
    · simp [itemPlace,argumentIndex,h,ty,guard,show (failure : Option Unit) = none from rfl]

theorem wrongType {header} (got : read key = some operand)
    (wrong : operand.ty ≠ some .int) : itemPlace c read p header key = none := by
  simp [itemPlace,argumentIndex,got,wrong,guard,show (failure : Option Unit) = none from rfl]

theorem asValue (found : read subject = some base)
    (kind : base.ty = some .slice ∨ base.ty = some (.table .growing))
    (single : split ":" key = [key]) :
    subscript c read p subject key =
      (itemPlace c read p base.code key).map ItemPlace.value := by
  rcases kind with k|k <;>
    simp [subscript,found,k,guard,selection,single] <;>
      cases itemPlace c read p base.code key <;> rfl

-- Exact lists retain even duplicate effects and the original bounds
-- policy. There is no implicit read between the key and the RHS.
theorem order (x : ItemPlace) (rhs : List Step) (write : Site) :
    x.value.code = x.header ++ x.key ++ [.pick x.site .item x.policy,.load x.site] ∧
    x.store write rhs = x.header ++ x.key ++ [.pick x.site .item x.policy] ++ rhs ++
      [.store write] := by
  simp [value,capture,store,List.append_assoc]

theorem parallel (x : ItemPlace) (rhs : List Step) (write : Site) :
    let dst : Parallel.Destination := ⟨some .int,x.capture,.store write,[]⟩
    Parallel.prepare [dst] [rhs] =
      x.capture ++ rhs ++ [.arrange [true],.store write] := by
  simp [Parallel.prepare,capture,List.append_assoc]

-- This statement applies to every signed index and either file policy.
-- The resulting view retains its generation but never owns the storage.
theorem extent {w v : Window} {i : Int} {native : Bool}
    (hit : checkedWindow native w .item [i] = some v) :
    sameAllocation v.base w.base ∧ v.owner = none ∧ v.mutable = w.mutable ∧
    v.size = 8 ∧ v.base.offset = w.base.offset + (position (w.size/8) i).toNat * 8 ∧
    v.base.offset + 8 ≤ w.base.offset + w.size := by
  unfold checkedWindow at hit
  split at hit
  · contradiction
  obtain ⟨same,own,write,_,bound⟩ := selectedBounds hit
  refine ⟨same,own,write,?_⟩
  simp only [selectWindow,segment] at hit
  split at hit
  · simp only [Window.project] at hit
    split at hit
    · cases hit
      have diff (x : Int) : x + 1 - x = 1 := by omega
      simp [diff] at bound ⊢
      exact bound
    · contradiction
  · contradiction

-- Address selection does not touch the heap and cannot discard an
-- enclosing operand, continuation, lexical environment or defer.
theorem pick (s : State) (fs : Package) (p : Site) (pol : IndexPolicy)
    (w : Window) (i : BitVec 64) (vs todo pending outer)
    (ready : s.frame.stack = .number i :: .view w :: vs) :
    advance s (.pick p .item pol) todo pending outer fs =
      match checkedWindow pol.native w .item [i.toInt] with
      | none => some (.stop (.trapped p "bounds"))
      | some v => some (.advance none none
          ⟨{s.frame with scopes := ⟨todo,pending⟩::outer, stack := .view v :: vs},s.saved⟩) := by
  cases hit : checkedWindow pol.native w .item [i.toInt] <;>
    simp [advance,ready,Subscript.arity,List.mapM_cons,hit]

theorem access (s : State) (fs : Package) (p : Site) (v : Window)
    (i : BitVec 64) (vs todo pending outer) (size : v.size = 8) :
    let before := {s.frame with scopes := ⟨todo,pending⟩::outer}
    (s.frame.stack = .view v :: vs →
      advance s (.load p) todo pending outer fs =
      some (.load p v 0 8 "int" fun x =>
        ⟨{before with stack := .number (Pilot.decode x) :: vs},s.saved⟩)) ∧
    (s.frame.stack = .number i :: .view v :: vs →
      advance s (.store p) todo pending outer fs =
      some (.store p v 0 (Pilot.encode i) ⟨{before with stack := vs},s.saved⟩)) := by
  constructor <;> intro ready <;> simp [advance,ready,size]

end ItemPlace
end Production.Standard.Calls
