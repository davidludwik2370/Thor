import P3AllResults
import P3RowTests
import P3ContainerTests

namespace Production.Standard.Packages.RowResults
open PartC Flow Contracts.Rows
open RequestTests (host)
open Reviewed.Tests (prepared ask)
open Tests (substitute)
open Calibration (single store loaded)
open Calls.Tests (supports)
open Blocks.Tests (initialHeap)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 85000000

def inspectRow (text : String) : Option Caller.Judgment :=
  let i := single text
  if loaded text && (Reference.readFile host i).isNone &&
    (Blocks.recognize host i).isNone && (Calls.recognize host i).isNone then
    rowDecision (store text) host i 1
  else none

theorem selected {text hs scripts} (denial : inspectRow text = some (.accepted hs scripts)) {env : Scope.Equipment}
    (more : Source) {act} (member : act ∈ [.build,.run,.vet])
    (ready : env host (Scope.profile host (prepared text act).command)) :
    Reviewed.standard env more host (ask text act) =
      some ((prepared text act).settings host,.valid (Flow.runtime (Caller.runtime hs scripts) [])) := by
  unfold inspectRow at denial
  dsimp only at denial
  split at denial <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨load,scalar⟩,block⟩,calls⟩ := ok
  have canon : Reviewed.canonical (prepared text act) = single text := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> rfl
  have same : Physical.effective (ask text act) = store text := by funext q; cases q <;> rfl
  rw [Reviewed.atEntry (Calibration.entry load member ready) more,canon,same]
  simp only [Reviewed.decideSource,scalar,Blocks.extend,block,Calls.extend,calls,
    rowSelected denial,Caller.Judgment.plan,Flow.resolve,Option.map_some]

-- This check does not get to choose a favorable append outcome.
def trial (text : String) (steps : Nat) : Option (List Effect) := do
  let .accepted hs scripts ← inspectRow text | none
  let first ← scripts.head?
  let run := fun xs => Flow.finish (m := Caller.machine scripts (Caller.invoke hs)) steps
    (Caller.beginState scripts (Caller.invoke hs) xs)
  let answer ← run first
  guard (scripts.all fun xs =>
    decide (run xs = some ⟨answer.output,.returned [],Literal.initial⟩))
  return answer.output

variable {text : String} {steps : Nat} {out : List Effect}

theorem full (ran : trial text steps = some out) :
    ∃ hs scripts, inspectRow text = some (.accepted hs scripts) ∧ scripts ≠ [] ∧
    ∀ xs ∈ scripts, Flow.finish (m := Caller.machine scripts (Caller.invoke hs)) steps
      (Caller.beginState scripts (Caller.invoke hs) xs) = some ⟨out,.returned [],Literal.initial⟩ := by
  unfold trial at ran
  obtain ⟨j,ok,rest⟩ := Option.bind_eq_some_iff.mp ran
  cases j with
  | invalid _ => contradiction
  | accepted hs scripts =>
    obtain ⟨xs,first,more⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨answer,_,last⟩ := Option.bind_eq_some_iff.mp more
    simp [guard] at last
    split at last
    · rename_i each
      change some answer.output = some out at last
      cases last
      refine ⟨hs,scripts,ok,?_,each⟩
      rintro rfl
      contradiction
    · contradiction

variable {t : Tools} {more : Source} {a : Attempt}

theorem built (ran : trial text steps = some out)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t text .build) (args stdin) :
    ∃ y s image, Client.Exit t.processor a (ask text .build) (.done y) s 0 ∧ s.published = [image] ∧
      ∀ o, t.processor.execute a.platform image (initial args stdin) o ↔
        o = .finite out (.returned []) (initialHeap stdin).shared := by
  obtain ⟨hs,scripts,selection,ne,done⟩ := full ran
  have good := selected selection (env := t.equipment) more (act := .build) (by simp) ready
  have req : Client.Request (ask text .build) (prepared text .build).command .build :=
    ⟨rfl,rfl,rfl⟩
  have ret := Caller.uniform (hs := hs) steps ne done args stdin
  exact publication (opt := (prepared text .build).settings host) (b := Flow.runtime (Caller.runtime hs scripts) [])
    correct fair (by rw [platform]; exact good) req ret

theorem ran (ran : trial text steps = some out)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t text .run) :
    ∃ y s child, Client.Exit t.processor a (ask text .run) (.done y) s 0 ∧
      s.children = [child] ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o ↔
        o = .finite out (.returned []) Literal.initial := by
  obtain ⟨hs,scripts,selection,ne,done⟩ := full ran
  have good := selected selection (env := t.equipment) more (act := .run) (by simp) ready
  have req : Client.Request (ask text .run) (prepared text .run).command .run :=
    ⟨rfl,rfl,rfl⟩
  have ret := Caller.uniform (hs := hs) steps ne done [] []
  obtain ⟨y,s,child,_,_,_,exit,children,_,_,_,result,_⟩ :=
    invocation (opt := (prepared text .run).settings host) (b := Flow.runtime (Caller.runtime hs scripts) [])
      correct fair (by rw [platform]; exact good) req ret
  exact ⟨y,s,child,exit,children,result⟩

theorem vetted (ran : trial text steps = some out)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t text .vet) :
    ∃ y s report, Client.Exit t.processor a (ask text .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode := by
  obtain ⟨hs,scripts,selection,ne,done⟩ := full ran
  have good := selected selection (env := t.equipment) more (act := .vet) (by simp) ready
  have req : Client.Request (ask text .vet) (prepared text .vet).command .vet :=
    ⟨rfl,rfl,rfl⟩
  obtain ⟨y,s,n,r,exit,shown,_,legal,_⟩ :=
    verification (a := a) (opt := (prepared text .vet).settings host) (b := Flow.runtime (Caller.runtime hs scripts) [])
      correct fair (by rw [platform]; exact good) req
  obtain ⟨rfl,ok⟩ := legal (Caller.allPaths (e := Caller.invoke hs) ne (fun xs mem => ⟨_,_,done xs mem⟩))
  exact ⟨y,s,r,exit,shown,ok⟩



def demo := Contracts.Containers.Tests.raw
def expected := [Blocks.newline 17]
theorem histories : trial demo 100 = some expected := by decide +kernel
theorem retained : trial (substitute demo "data, true" "data, false") 100 = some [] := by
  decide +kernel

theorem afterTake : RowExample.refusal (substitute demo "delete(saved)" "delete(data)") =
    some ⟨"check","contract-take",("/p/main.thor",650,654),[("/p/main.thor",579,602)]⟩ := by
  decide +kernel

theorem afterDrain : RowExample.refusal
    (substitute demo "delete(rows)" "delete(rows[0]); delete(rows)") =
    some ⟨"check","contract-drain",("/p/main.thor",972,976),[]⟩ := by decide +kernel

end Production.Standard.Packages.RowResults
