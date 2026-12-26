import P3GeneralMixedRule
import P3GeneralChecking

/- Use the original typed constructors at the entry as well as in
   procedure bodies. A staged terminal installs their actual call table.
   Preflight and all selected host jobs use the projected command. -/
namespace Production.Standard.General.Requests.Plan
open PartC Source
set_option autoImplicit false

variable {α : Type}

theorem entries {files cmd} {root : Mixed.Basis α} {domain : Context → Prop}
    {forms : Context → Option Wiring.Form} {b : Entries α}
    (active : ∀ c, domain c ↔ (forms c).isSome)
    (all : ∀ c, Option.Rel (Mixed.Formed files cmd root) (forms c) (b c)) :
    Prepared (Mixed.dictionary files cmd root) domain b := by
  apply Wiring.prepared active
  intro c
  have h := all c
  generalize forms c = f, b c = t at *
  cases h with
  | none => exact .none
  | some formed => exact .some (NameRules.connects formed.2)

-- No new table or source interpreter is admitted between compiling
-- a required expression and interpreting its enclosing program.
def runtime (p : Reference.Program α) : Sequence.Runtime α :=
  ⟨p.entryRules,p.domain,p.entries,p.prepared,
    {p.frame with table := Package.byRule p.covered},p.api,p.required⟩

theorem installed (p : Reference.Program α) (effects) :
    Sequence.selected (runtime p) = p.selected ∧
    Sequence.semantics (runtime p) effects = p.semantics effects := by
  refine ⟨rfl,?_⟩
  simp only [runtime,Sequence.semantics,Sequence.evaluated,Package.sameTable]
  rfl

-- The declaration check gates access to the steps, including the
-- distinction between no interpretation and no terminating result.
structure Draft (α : Type) where
  check : Preflight
  steps : Unit → Option (Sequence.Steps α)

abbrev Prepare (α : Type) := Platform → Origins.Prepared → Draft α

def reader (f : Prepare α) : Extension.Reader :=
  fun p i => Checks.request (Sequence.Fold.profile i.command) (f p i).check (f p i).steps

variable {env : Scope.Equipment} {p : Platform} {x : Input} {i j : Origins.Prepared}
   {f : Prepare α}

theorem decision (same : Same i j) (d : Decision) :
    reading (uniform (reader f)) p x j = .decided d ↔
    let c := project i.command
    let a := f p {i with command := c}
    (a.check = .ready ∧ ∃ steps, a.steps () = some steps ∧
      Sequence.decision (Sequence.finish (Sequence.Fold.profile c) steps []) = some d) ∨
    ∃ first more, a.check = .invalid first more ∧ d = .invalid first more := by
  rw [reading,← common _ same,uniform,normalize same.1]
  exact Checks.completed

-- One definition gap at a required step stays missing across ordinary
-- commands with equal source settings. Earlier rejection has priority.
theorem incomplete (same : Same i j) {a : Draft α}
    (prepared : f p {i with command := project i.command} = a)
    (valid : a.check = .ready) (gap : a.steps () = none) :
    reading (uniform (reader f)) p x j = .missing := by
  rw [reading,← common _ same,uniform,normalize same.1,reader,prepared,valid]
  simp [Checks.request,prepare,gap,assess]

theorem reached (same : Same i j) (entry : Scope.Entry env p x j)
    {a : Draft α} (prepared : f p {i with command := project i.command} = a)
    (valid : a.check = .ready) {steps} (formed : a.steps () = some steps)
    {app : Reference.Program α} {log : List Effect}
    (endState : Sequence.finish (Sequence.Fold.profile (project i.command)) steps [] =
      .ready (runtime app) log) (rest : Flow.Source) :
    language env (uniform (Extension.applyTo (reader f) rest)) p x =
      some (j.settings p,.valid (app.semantics log)) ∧
    (app.semantics log).memory = Flow.memory app.selected.machine := by
  refine ⟨?_,(app.outcome (Physical.effective x) log).2⟩
  apply delivered (rules := uniform (reader f)) entry _ (uniform rest)
  apply (decision same _).mpr
  dsimp only
  rw [prepared]
  exact .inl ⟨valid,steps,formed,by rw [endState,Sequence.decision,(installed app log).2]⟩

end Production.Standard.General.Requests.Plan
