import P3GeneralTraceTree
import P3GeneralRowReplay

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime Resolved
set_option autoImplicit false

-- The mutual helper used for call arguments also supplies parallel
-- destinations and result lists. It must retain every position and
-- refuse the entire list when one operand cannot be translated.
theorem sequence (xs : List Core.Expr) : liftMany xs = xs.mapM liftTree := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [liftMany,List.mapM_cons,ih]

theorem callOrder {p key xs body} (hit : liftTree (.direct p key xs) = some body) :
    ∃ args, body = .direct p key args ∧ xs.length = args.length ∧
      ∀ i : Nat, xs[i]?.bind liftTree = args[i]? := by
  rw [liftTree,sequence] at hit
  obtain ⟨args,all,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨args,rfl,Origins.position all⟩

theorem failedOperand {xs : List Core.Expr} {x} (mem : x ∈ xs)
    (failed : liftTree x = none) (p key) :
    liftTree (.direct p key xs) = none := by
  induction xs with
  | nil => contradiction
  | cons head tail ih =>
    rw [liftTree,liftMany]
    rcases List.mem_cons.mp mem with rfl|more
    · simp [failed]
    · have skipped := ih more
      rw [liftTree] at skipped
      cases h : liftMany tail with
      | none => simp
      | some args => rw [h] at skipped; contradiction

end Production.Standard.General.History.SourcePlace.Calls.Replay
