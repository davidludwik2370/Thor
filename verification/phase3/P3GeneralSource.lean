import P3ExtensionTotal

/- A general interpreter can be the primary source definition. It need
   not duplicate the dispatch order of any restricted reader. What it
   must do to reuse all earlier results is agree on *every* settled
   input, including negative decisions and nontermination. -/
namespace Production.Standard.General
open PartC Reviewed Reviewed.Coverage
open Extension (Reader applyTo FixedBy Tasks)
set_option autoImplicit false

-- Only the prepared source and platform enter the plan. Restore the
-- actual request settings outside the shared project interpretation.
noncomputable def language (env : Scope.Equipment) (rules : Flow.Source) : Book :=
  Flow.book env (fun p i => rules p (canonical i))

def Agrees (env : Scope.Equipment) (read : Reader) (rules : Flow.Source) :=
  ∀ p x, FixedBy read env p x → ∀ rest,
    standard env (applyTo read rest) p x = language env rules p x

variable {env : Scope.Equipment} {read : Reader} {rules : Flow.Source}
  {p : Platform} {x : Input} {i : Origins.Prepared} {t : Tools}

theorem pending (openCase : ¬FixedBy read env p x) :
    standard env (applyTo read rules) p x = language env rules p x := by
  by_cases admitted : ∃ j, Scope.Entry env p x j
  · obtain ⟨j,entry⟩ := admitted
    obtain ⟨old,gap⟩ := (Extension.missingBy entry).mp openCase
    obtain ⟨n,earlier⟩ := (missing entry).mp old
    rw [delegated entry earlier,language,Flow.selected entry]
    simp only [applyTo,gap,Option.getD_none]
  · exfalso
    apply openCase
    intro a b
    have outside (more : Flow.Source) : standard env more p x = none := by
      cases h : standard env more p x with
      | none => rfl
      | some result =>
        obtain ⟨j,entry,_⟩ := (domain (env := env) (more := more) (p := p) (x := x)).mp
          (Option.isSome_iff_exists.mpr ⟨_,h⟩)
        exact (admitted ⟨_,entry⟩).elim
    rw [outside,outside]

-- This is an iff. No agreement on previously unsupported syntax is
-- required, and no old success can hide a new interpretation error.
theorem exactAgreement :
    Agrees env read rules ↔ standard env (applyTo read rules) = language env rules := by
  constructor
  · intro h
    funext host request
    by_cases settled : FixedBy read env host request
    · exact h _ _ settled _
    · exact pending settled
  · intro h host request fixed more
    rw [fixed more rules,h]

-- The source of truth no longer consults the pilot. A conflict blocks
-- reusing its proof for this request even if both programs check.
theorem conflict {rest : Flow.Source} (fixed : FixedBy read env p x)
    (different : standard env (applyTo read rest) p x ≠ language env rules p x) :
    ¬Agrees env read rules := fun same => different (same _ _ fixed _)

def Unsettled (read : Reader) (rules : Flow.Source) (t : Tools) :=
  Primary.On (language t.equipment rules) t (fun host y _ => ¬FixedBy read t.equipment host y)

theorem ordinary (same : Agrees t.equipment read rules) :
    Primary.All (language t.equipment rules) t ↔ Tasks read t ∧ Unsettled read rules t := by
  constructor
  · intro all
    refine ⟨Extension.exactTasks.mp ?_,fun a y c o d fair program req action _ =>
      all a y c o d fair program req action trivial⟩
    intro a y c o d fair known req action
    exact all a y c o d fair (by rw [← exactAgreement.mp same]; exact known _) req action trivial
  · rintro ⟨settled,more⟩ a y c o d fair program req action _
    by_cases fixed : FixedBy read t.equipment a.platform y
    · exact Extension.fromTasks settled a y c o d fair
        (fun rest => by rw [same _ _ fixed rest]; exact program) req action
    · exact more a y c o d fair program req action fixed

-- A direct observable-command proof does not require a model of each
-- private compiler pass. The remaining clauses of Correct still apply.
theorem whole (same : Agrees t.equipment read rules) :
    Correct (language t.equipment rules) t ↔
      (Tasks read t ∧ Unsettled read rules t) ∧ Primary.Rest (language t.equipment rules) t := by
  rw [Primary.factor,ordinary same]

-- If the general layer contradicted a restricted rejection, no collection
-- of successful examples could discharge Agrees.
theorem reject {rest : Flow.Source} {opt cause causes} (fixed : FixedBy read env p x)
    (same : Agrees env read rules) (entry : Scope.Entry env p x i)
    (known : standard env (applyTo read rest) p x = some (opt,.invalid cause causes)) :
    Flow.resolve (Physical.effective x) [] (rules p (canonical i)) =
      some (.invalid cause causes) ∧ i.settings p = opt := by
  rw [same _ _ fixed rest,language,Flow.selected entry] at known
  obtain ⟨d,ran,eq⟩ := Option.map_eq_some_iff.mp known
  cases eq
  exact ⟨ran,rfl⟩

end Production.Standard.General
