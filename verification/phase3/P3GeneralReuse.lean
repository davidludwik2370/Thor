import P3GeneralObservations

namespace Production.Standard.General
open PartC Reviewed Extension Primary
set_option autoImplicit false

abbrev AnswerAt := Option (Options × Decision)

-- Match on both successes and refusals. No change from success to
-- divergence, lost source cause, or change of settings is allowed.
inductive Corresponds : AnswerAt → AnswerAt → Prop where
  | absent : Corresponds none none
  | decided {d e} (opt : Options) : Related d e →
      Corresponds (some (opt,d)) (some (opt,e))

theorem Corresponds.same (o : AnswerAt) : Corresponds o o := by
  rcases o with _ | ⟨opt,valid|invalid⟩
  · exact .absent
  · exact .decided _ (.valid ⟨rfl,⟨Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩)
  · exact .decided _ (.invalid _ _)

theorem Corresponds.forwards {opt d other}
    (h : Corresponds (some (opt,d)) other) : ∃ e, other = some (opt,e) ∧ Related d e := by
  cases h with | decided _ he => exact ⟨_,rfl,he⟩

theorem Corresponds.backwards {opt d other}
    (h : Corresponds other (some (opt,d))) : ∃ e, other = some (opt,e) ∧ Related e d := by
  cases h with | decided _ he => exact ⟨_,rfl,he⟩

def Compatible (env : Scope.Equipment) (read : Reader) (rules : Flow.Source) :=
  ∀ p x, FixedBy read env p x →
    Corresponds (standard env (applyTo read rules) p x) (language env rules p x)

variable {env : Scope.Equipment} {read : Reader} {rules : Flow.Source} {t : Tools}

theorem sufficient (old : Agrees env read rules) : Compatible env read rules := by
  intro p x fixed
  rw [old _ _ fixed rules]
  exact .same _

theorem onlyOverlap :
    Compatible env read rules ↔ ∀ p x,
      Corresponds (standard env (applyTo read rules) p x) (language env rules p x) := by
  constructor
  · intro h p x
    by_cases fixed : FixedBy read env p x
    · exact h p x fixed
    · rw [General.pending fixed]; exact .same _
  · exact fun h p x _ => h p x

-- A fixed implementation of the full rules is used uniformly. The
-- earlier fragment is only a proof strategy, never the authority on an
-- overlap. Each unresolved case stays in the independent specification.
theorem reuse (matchesAll : Compatible t.equipment read rules) :
    All (language t.equipment rules) t ↔
      Tasks read t ∧ Unsettled read rules t := by
  have agrees := onlyOverlap.mp matchesAll
  constructor
  · intro h
    refine ⟨exactTasks.mp ?_,fun a y c o d fair answer req action _ =>
      h _ _ _ _ _ fair answer req action trivial⟩
    intro a x c opt d fair settled cmd action
    have yes := agrees a.platform x
    rw [settled rules] at yes
    obtain ⟨e,source,related⟩ := yes.forwards
    exact related.swap.duty (h a x c opt e fair source cmd action trivial)
  · rintro ⟨checked,later⟩ a x c opt d fair accepted request action _
    by_cases fixed : FixedBy read t.equipment a.platform x
    · have yes := agrees a.platform x
      rw [accepted] at yes
      obtain ⟨e,hit,related⟩ := yes.backwards
      exact related.duty (fromTasks checked a x c opt e fair
        (fun rest => (fixed rest rules).trans hit) request action)
    · exact later a x c opt d fair accepted request action fixed

theorem goal (overlap : Compatible t.equipment read rules) :
    Correct (language t.equipment rules) t ↔
      (Tasks read t ∧ Unsettled read rules t) ∧ Rest (language t.equipment rules) t := by
  rw [factor,reuse overlap]

end Production.Standard.General
