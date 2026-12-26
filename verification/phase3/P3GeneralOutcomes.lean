import P3GeneralSource
import P3GeneralTypes

/- Definedness of the reference source rules. An uncovered form is a
   limitation of this definition. Divergent required computation,
   rejection and runtime behavior all need a positive source derivation. -/
namespace Production.Standard.General
open PartC Reviewed
set_option autoImplicit false

inductive Assessment where
  | missing
  | diverges
  | decided (answer : Decision)

noncomputable def assess (world : ThorShipReads.World) : Option Flow.Plan → Assessment
  | none => .missing
  | some plan =>
    match Flow.resolve world [] plan with
    | none => .diverges
    | some d => .decided d

theorem incomplete {w plan} : assess w plan = .missing ↔ plan = none := by
  cases plan with
  | none => simp [assess]
  | some p => cases h : Flow.resolve w [] p <;> simp [assess,h]

theorem divergent {w plan} : assess w plan = .diverges ↔
    ∃ derivation, plan = some derivation ∧ Flow.Infinite w derivation := by
  cases plan with
  | none => simp [assess]
  | some p =>
    cases h : Flow.resolve w [] p <;>
      simp [assess,← Flow.onlyDivergence (es := []),h]

theorem decided {w plan answer} : assess w plan = .decided answer ↔
    ∃ derivation, plan = some derivation ∧ Flow.resolve w [] derivation = some answer := by
  cases plan with
  | none => simp [assess]
  | some p => cases h : Flow.resolve w [] p <;> simp [assess,h]

-- Keep the exact invocation in the theorem. Specializing a different
-- command, platform or build configuration cannot cover a missing rule.
variable {env : Scope.Equipment} {p : Platform} {x : Input} {i : Origins.Prepared}
  {rules : Extension.Reader}

noncomputable def reading (r : Extension.Reader) (host : Platform) (request : Input)
    (input : Origins.Prepared) :=
  assess (Physical.effective request) (r host (canonical input))

theorem delivered (entry : Scope.Entry env p x i) {decision}
    (found : reading rules p x i = .decided decision) (rest : Flow.Source) :
    language env (Extension.applyTo rules rest) p x = some (i.settings p,decision) := by
  obtain ⟨plan,hit,settled⟩ := decided.mp found
  rw [language, Flow.selected entry]
  simp [Extension.applyTo,hit,settled]

theorem nontermination (entry : Scope.Entry env p x i)
    (running : reading rules p x i = .diverges) (rest : Flow.Source) :
    language env (Extension.applyTo rules rest) p x = none := by
  obtain ⟨plan,hit,pending⟩ := divergent.mp running
  have no := (Flow.onlyDivergence (es := [])).mpr pending
  rw [language, Flow.selected entry]
  simp [Extension.applyTo,hit,no]

-- A missing interpretation really can change the command obligation.
-- Use two incompatible hypothetical completions only to refute
-- independence. Neither is a default interpretation of a Thor program.
theorem unresolved (entry : Scope.Entry env p x i)
    (gap : reading rules p x i = .missing) :
    ∃ a b : Flow.Source,
      language env (Extension.applyTo rules a) p x ≠
        language env (Extension.applyTo rules b) p x := by
  have miss := incomplete.mp gap
  let chooseRule (tag : String) : Flow.Source :=
    fun _ _ => .reject ⟨"check",tag,("",0,0),[]⟩ []
  refine ⟨chooseRule "one",chooseRule "two",?_⟩
  simp [language,Flow.selected entry,Extension.applyTo,miss,chooseRule,Flow.resolve]

def Covers (equipment : Scope.Equipment) (r : Extension.Reader) :=
  ∀ host request input, Scope.Entry equipment host request input →
    reading r host request input ≠ .missing

theorem completeExactly :
    Covers env rules ↔
      ∀ a b : Flow.Source, language env (Extension.applyTo rules a) =
        language env (Extension.applyTo rules b) := by
  constructor
  · intro covered a b
    funext host request
    by_cases valid : ∃ input, Scope.Entry env host request input
    · obtain ⟨input,entry⟩ := valid
      cases got : reading rules host request input with
      | missing => exact (covered host request input entry got).elim
      | diverges => rw [nontermination entry got a,nontermination entry got b]
      | decided answer => rw [delivered entry got a,delivered entry got b]
    · simp [language,Flow.book,valid]
  · intro fixed host request input entry gap
    obtain ⟨a,b,against⟩ := unresolved entry gap
    exact against (congrFun (congrFun (fixed a b) host) request)

end Production.Standard.General
