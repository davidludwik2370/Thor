import P3GeneralReference
import P3GeneralPlacement

/- One language for a read-only executable project. Report policy, caches
   and the runtime argument vector never select a different source rule.
   Keep the actual invocation for the surrounding command obligations. -/
namespace Production.Standard.General.Requests
open PartC Reviewed
set_option autoImplicit false

-- After parsing and admission. Selection modes, edits and test entry
-- points have their own duties. A field's operand is never a switch.
def executable (c : Argv.Command) : Bool :=
  [.build,.run,.vet].contains c.action &&
  !c.options.any (fun f => ["--ask","--apply"].contains f.head) &&
  !c.flags.any (fun f => (f.toList.dropWhile (· == '-')).takeWhile
    (fun x => x != ':' && x != '=') == "build-mode".toList)

-- Escalating an unresolved report may fail the command. The source
-- meaning is still the same. Preserve the policy on the outer command.
def report (a : ThorShipPlan.Action) (f : Argv.Field) :=
  Client.presentation a f || (a == .vet && f == ⟨"--unverified=error",none⟩)

def project (c : Argv.Command) : Argv.Command :=
  {c with
    action := .build, arguments := []
    options := c.options.filter (fun f => !report c.action f)}

def key (i : Origins.Prepared) : Origins.Prepared :=
  if executable i.command then {i with command := project i.command} else i

def uniform {α : Type _} (r : Platform → Origins.Prepared → α) (p : Platform)
    (i : Origins.Prepared) := r p (key i)

variable {p : Platform} {i j : Origins.Prepared} {x y : Input}

-- Compatibility with the earlier collection-only normalization.
theorem normalize (h : executable i.command) :
    key (canonical i) = {i with command := project i.command} := by
  unfold canonical
  dsimp only
  split
  · rename_i plain
    simp only [Bool.and_eq_true] at plain
    have empty : i.command.options.filter (fun f => !report i.command.action f) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro f member
      have yes := List.all_eq_true.mp plain.1.2 f member
      simp [report,yes]
    simp [key,executable,project,empty]
  · unfold key; rw [ite_eq_left h]

-- These are the exact preparation fields, including roots, overlay
-- contents, ordered option operands, definitions, target and input bytes.
def Same (i j : Origins.Prepared) :=
  executable i.command ∧ executable j.command ∧
  {i with command := project i.command} = {j with command := project j.command}

theorem common {α : Type _} (r : Platform → Origins.Prepared → α) (same : Same i j) :
    uniform r p (canonical i) = uniform r p (canonical j) := by
  rw [uniform,uniform,normalize same.1,normalize same.2.1,same.2.2]

theorem shared (r : Extension.Reader) (same : Same i j)
    (world : Physical.effective x = Physical.effective y) :
    reading (uniform r) p x i = reading (uniform r) p y j := by
  rw [reading,reading,common r same,world]

-- Includes missing-reader fallbacks. A different publication, vet
-- diagnostic or launch cannot substitute a different source decision.
theorem selected {env : Scope.Equipment} (entry : Scope.Entry env p x i)
    (r : Flow.Source) (h : executable i.command) :
    language env (uniform r) p x =
      (Flow.resolve (Physical.effective x) [] (r p {i with command := project i.command})).map
        (i.settings p,·) := by
  rw [language, Flow.selected entry,uniform,normalize h]

theorem transport {env : Scope.Equipment} (entry : Scope.Entry env p y j)
    {r : Extension.Reader} {d : Decision} (same : Same i j)
    (world : Physical.effective x = Physical.effective y)
    (known : reading (uniform r) p x i = .decided d) (rest : Flow.Source) :
    language env (uniform (Extension.applyTo r rest)) p y = some (j.settings p,d) := by
  rw [shared r same world] at known
  exact delivered entry known (uniform rest)

theorem ordinary {env : Scope.Equipment} (entry : Scope.Entry env p y j)
    {r : Extension.Reader} {plan mode b} (same : Same i j)
    (found : r p {i with command := project i.command} = some plan)
    (built : Reference.FromRules mode plan) (rest : Flow.Source) :
    language env (uniform (Extension.applyTo r rest)) p y =
        some (j.settings p,.valid b) ↔
      ∃ (t : Reference.Terminal mode) (all : List Effect),
        Reference.Reaches (Physical.effective y) t all plan [] ∧
        b = t.semantics all ∧ b.memory = Flow.memory t.machine := by
  have atTarget : uniform r p (canonical j) = some plan := by
    rw [← common r same,uniform,normalize same.1,found]
  exact Reference.ordinary entry atTarget built (uniform rest)

end Production.Standard.General.Requests
