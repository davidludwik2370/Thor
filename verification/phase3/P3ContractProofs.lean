import P3ContractCheck

namespace Production.Standard.Contracts
open PartC Calls
set_option autoImplicit false

-- The test is on backing storage, regardless of which variables and
-- projections were used to reach it or which argument was listed first.
theorem separation {xs : List Actual} {a b : Actual} {id : Site}
    (ha : a ∈ xs) (hb : b ∈ xs) (linear : a.demand.clause.kind.linear)
    (other : a.demand.input.binder ≠ b.demand.input.binder)
    (left : id ∈ a.ref.roots) (right : id ∈ b.ref.roots) :
    clashes xs = true := by
  have shared : overlap a.ref.roots b.ref.roots := by
    exact List.any_eq_true.mpr ⟨id,left,by simpa using right⟩
  exact List.any_eq_true.mpr ⟨a,ha,Bool.and_eq_true_iff.mpr ⟨linear,
    List.any_eq_true.mpr ⟨b,hb,by simp [other,shared]⟩⟩⟩

-- A successful use has no retired source, even when the returned view
-- could refer to several allocations.
theorem live {s next : Frame} {r : Reference} {unique : Bool}
    (ok : s.touch r unique = .ok next) : ∀ id ∈ r.roots, s.ended.lookup id = none := by
  cases h : r.roots.findSome? (s.ended.lookup ·) with
  | none => exact List.findSome?_eq_none_iff.mp h
  | some p => simp [Frame.touch, h, reject] at ok

-- An owning return gives the caller a new obligation. The return
-- cannot make an earlier alias to a transferred input usable again.
theorem noRevival {s next : Frame} {r : Reference} {id p fresh : Site}
    (old : s.ended.lookup id = some p) (stale : id ∈ r.roots) (unique : Bool) :
    (s.received fresh).touch r unique ≠ .ok next := by
  intro h
  have clear : s.ended.lookup id = none := live h id stale
  simp [old] at clear

-- Every feasible result of every represented path must agree with
-- each guarded demand. An unknown result commits to both outcomes.
theorem guardsSound {f : Spec} {paths : List Frame} {d : Demand} {s : Frame} {b : Bool}
    (ok : guards f paths = .ok ()) (param : d ∈ f.inputs) (guarded : d.clause.test.isSome)
    (exitPath : s ∈ paths) (answer : yieldsFlag s b) :
    (s.ended.lookup d.input.binder).isSome = d.moves b := by
  have someGuard : f.guarded := List.any_eq_true.mpr ⟨d,param,guarded⟩
  have allOk : f.inputs.find? (broken paths) = none := by
    cases h : f.inputs.find? (broken paths) with
    | none => rfl
    | some bad =>
      simp [guards,someGuard,h,outside,reject] at ok
      split at ok <;> contradiction
  apply Classical.byContradiction
  intro disagree
  have mismatch : broken paths d := by
    exact Bool.and_eq_true_iff.mpr ⟨guarded,List.any_eq_true.mpr ⟨s,exitPath,
      List.any_eq_true.mpr ⟨b,by cases b <;> simp,by simp [answer,honors,disagree]⟩⟩⟩
  exact List.find?_eq_none.mp allOk d param mismatch

end Production.Standard.Contracts
