import P3PlaceProofs
namespace Production.Standard.Calls.Parallel
open PartC
set_option autoImplicit false
set_option maxHeartbeats 2200000

private theorem arity {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => simp at ok; simp [ok]
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,tail,h,rfl⟩ := ok
    exact congrArg Nat.succ (ih h)

private abbrev Mark := Block × Option Cause
private def snapshot (s : Mark) := (s.1.check,s.1.code)

private theorem stable {xs : List (Destination × List Step)} {start stop : Mark}
    {go : Destination × List Step → Mark → Option (ForInStep Mark)}
    (run : forIn xs start go = some stop)
    (each : ∀ x s y, go x s = some y →
      ∃ s', y = .yield s' ∧ snapshot s' = snapshot s) :
    snapshot stop = snapshot start := by
  induction xs generalizing start with
  | nil => simp at run; subst stop; rfl
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨y,pass,tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨s,rfl,same⟩ := each x start y pass
    exact (ih tail).trans same

theorem checksPreserveCode {s t : Block} {p dst rhs} (ok : copies s p dst rhs = some t) :
    (t.check,t.code) = (s.check,s.code) := by
  simp [copies,Option.bind_eq_some_iff] at ok
  obtain ⟨last,err,pass,rfl⟩ := ok
  apply stable pass
  rintro ⟨d,code⟩ ⟨curr,err⟩ y step
  simp only at step
  repeat' split at step
  all_goals simp [guard,Option.bind_eq_some_iff] at step
  all_goals
    try obtain ⟨_,_,_,_,step⟩ := step
    try obtain ⟨_,_,step⟩ := step
    try subst y
    simp [snapshot,Block.forget]
  all_goals split <;> simp

-- A successful reading commits to one plan. Neither side is resolved
-- in a partially updated environment. All earlier instructions survive.
theorem assembly {before after : Block} {p : Site} {lhs rhs : List Node}
    (hit : assign before p lhs rhs = some after) :
    ∃ ds rs, (arguments lhs).mapM (resolve before.check p) = some ds ∧
      ds.length = (arguments rhs).length ∧ ds.length = rs.length ∧
      after.check = before.check ∧
      after.code = before.code ++ prepare ds rs := by
  simp [assign,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨ds,resolve,⟨_,size⟩,rs,checked,next,moves,rfl⟩ := hit
  have count := arity checked
  simp [size] at count
  have hc := checksPreserveCode moves
  exact ⟨ds,rs,resolve,size,size.trans count,congrArg Prod.fst hc,
    congrArg (fun pair : Check × List Step => pair.2 ++ prepare ds rs) hc⟩
end Production.Standard.Calls.Parallel
