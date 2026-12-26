import P3GeneralOrder

namespace Production.Standard.General.Control
open PartC
set_option autoImplicit false

variable {α : Type} {p : Project α}

-- The guard is before dispatch but after all actuals, and observes
-- the original target even when a later argument changes its source.
theorem nilDispatch {checked : Bool} {resolve : List α → Option Callee}
    {target h n xs ptr k j cs ys groups t l site}
    (capture : Runs p target h n xs (.normal ptr) k j) (absent : resolve ptr = none)
    (args : Arguments p cs k j ys groups t l) (fs : List (Frame α)) :
    ∃ r, Steps (Flow.motion p.machine) (config p h (indirect checked resolve target site cs) fs n)
      (xs ++ ys) r ∧ r.1 = t ∧
      (if checked then Flow.motion p.machine r
        (.halt (.trapped site "Cannot call a nil fn callback") t.shared)
       else Flow.Fault p.machine r) := by
  let go : List α → Term α := fun _ => if checked then trap site "Cannot call a nil fn callback"
    else .action (.indirect site none skip)
  let after : List α → Term α := fun got =>
    .bind (ordered cs) fun vs => match resolve got with
      | none => go vs
      | some key => .action (.indirect site key.1 (.call key site vs))
  have selected : after ptr = .bind (ordered cs) go := by
    simp [after,absent]
  refine ⟨config p t (go groups.flatten) fs l,?_,rfl,?_⟩
  · have endArgs : Steps (Flow.motion p.machine)
        (config p t (values groups.flatten) (.thenDo go::fs) l) []
        (config p t (go groups.flatten) fs l) :=
      .cons (out := none) (silent _ rfl) (.nil _)
    have trail := stepsTrans (args.done _) endArgs
    rw [List.append_nil] at trail
    have pop : Steps (Flow.motion p.machine)
        (config p k (values ptr) (.thenDo after::fs) j) ys
        (config p t (go groups.flatten) fs l) := by
      have start : Steps (Flow.motion p.machine)
          (config p k (after ptr) fs j) ys (config p t (go groups.flatten) fs l) := by
        rw [selected]
        exact .cons (out := none) (silent _ rfl) trail
      exact .cons (out := none) (silent _ rfl) start
    exact .cons (out := none) (silent _ rfl) (stepsTrans (capture _) pop)
  · cases checked
    · let e : Flow.Move p.machine := ⟨site,some (.indirect none),none,t,State.mk skip fs l⟩
      refine ⟨e,⟨0,rfl⟩,?_⟩
      intro allowed
      have bad := allowed (.indirect none) rfl True.intro
      contradiction
    · exact trapStops _ _ _ _ _ _

end Production.Standard.General.Control
