import P3GeneralCallScope
import P3GeneralExitCases

namespace Production.Standard.General.Agreement.Activation.Stack.Tests
open PartC Control Control.Cases History
set_option autoImplicit false

def call : Code := .call (key 5) (site 6) []
def cleanup (_ : Option Site) : Code := skip
def machine : Project W :=
  {Control.Cases.project false call with
   table := fun k => if k = key 5 then some (fun _ _ n =>
     if n = 0 then .ensure call cleanup else .finish (.ret (site 7) [8])) else none}
def initial := Authority.enter Literal.initial []
def state := config machine initial
def beginAt := state call [] 0
def parent := state (.ensure call cleanup) [.caller] 1
def invoke := state call [.unwind cleanup,.caller] 1
def innerEnd := state (.finish (.ret (site 7) [8])) [.caller,.unwind cleanup,.caller] 2
def waiting := state (values [8]) [.unwind cleanup,.caller] 2
def delayed := state skip [.saved (.normal [8]),.caller] 2
def outerEnd := state (values [8]) [.caller] 2
def complete := state (values [8]) [] 2
def outer : SiteOf := ⟨key 5,⟨site 6,0⟩,0⟩
def inner : SiteOf := ⟨key 5,⟨site 6,1⟩,1⟩
def labels : Data machine where
  paths _ _ := []
  inputs _ _ _ _ := []
  outputs _ _ _ := []
  flag _ values := some (key 8,"ok",0,values == [8])
def silent (q : Flow.Config machine.machine) : Flow.Move machine.machine :=
  ⟨none,none,none,q⟩
def line : Row := ⟨none,initial,none,initial,[]⟩

theorem recursive :
    Run (scope labels outer) outer.id beginAt outerEnd complete
      [line,line,line,line,line,line] [line] := by
  refine ⟨⟨[],.start ⟨[],[],Flow.emptyInput,rfl⟩⟩,rfl,?_,
    .more (e := silent complete) ⟨0,rfl⟩ (by intro _ h; contradiction) (.done _)⟩
  refine .step (e := silent parent) (by decide) ⟨0,rfl⟩ (by intro _ h; contradiction) ?_
  refine .step (e := silent invoke) (by decide) ⟨0,rfl⟩ (by intro _ h; contradiction) ?_
  refine .step (e := silent innerEnd) (by decide) ⟨0,rfl⟩ (by intro _ h; contradiction) ?_
  refine .step (e := silent waiting) (by decide) ⟨0,rfl⟩ (by intro _ h; contradiction) ?_
  refine .step (e := silent delayed) (by decide) ⟨0,rfl⟩ (by intro _ h; contradiction) ?_
  exact .step (e := silent outerEnd) (by decide) ⟨0,rfl⟩ (by intro _ h; contradiction) (.stop rfl)

theorem boundaries :
    (scope labels inner).entered invoke = some inner.id ∧
    (scope labels outer).entered invoke = none ∧
    (scope labels inner).returned innerEnd = some inner.id ∧
    (scope labels outer).returned innerEnd = none ∧
    (scope labels outer).returned waiting = none ∧
    (scope labels outer).returned delayed = none ∧
    (scope labels outer).returned outerEnd = some outer.id ∧
    (scope labels outer).returned complete = none := by decide +kernel

theorem cannotEndAtChild {xs ys} :
    ¬ Run (scope labels outer) outer.id beginAt innerEnd complete xs ys := by
  intro run
  have mismatch := (endpoints run).1
  contradiction

theorem cannotEndBeforeCleanup {xs ys} :
    ¬ Run (scope labels outer) outer.id beginAt waiting complete xs ys := by
  intro run
  have mismatch := (endpoints run).1
  contradiction

theorem cannotChangeActivation {xs ys} :
    ¬ Run (scope labels outer) inner.id beginAt outerEnd complete xs ys := by
  intro run
  have mismatch := run.entry
  contradiction

theorem afterCleanup :
    (observe (scope labels outer) outer.id beginAt outerEnd
      [line,line,line,line,line,line] [line]).flag =
      result outer.id (some (key 8,"ok",0,true)) := by
  obtain ⟨vs,found,_,_,ok⟩ := returned recursive
  have same : some ([8] : List W) = some vs := found
  cases same
  exact ok

end Production.Standard.General.Agreement.Activation.Stack.Tests
