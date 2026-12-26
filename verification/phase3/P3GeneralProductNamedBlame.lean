import P3GeneralTraceLocation
import P3GeneralProductNamedControls
namespace Production.Standard.General.History.SourcePlace.Calls.Products.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

open General.Reference.ClosedTests (api requested)

set_option synthInstance.maxSize 512
open General.Reference.Surface.Reporting

def blame (fs : Files) : Option Span := do
  let req := input fs .build
  let p ← program host req
  let trace ← Flow.violation (m := (project p).machine) 250 (beginAt p) []
  locate false (← Surface.Selection.sources host req) (← trace.getLast?)

def badAccess := [staleCopy,duplicate,freed,staleAlias,dropTwice,doubleField]

-- Only a witnessed failed access with a source span counts. A gap in
-- the reader or exhaustion of the finite test cannot create a failure.
theorem realAccess {fs pin} (hit : blame fs = some pin) :
    ∃ p trace, program host (input fs .build) = some p ∧ trace.getLast? = some pin.site ∧
      Vetting.Failure (Flow.memory (project p).machine) trace ∧
      ¬Vetting.Safe (Flow.memory (project p).machine) := by
  obtain ⟨p,built,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨trace,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,whereAt,span⟩ := Option.bind_eq_some_iff.mp rest
  have entered : Vetting.Reach (Flow.memory (project p).machine) (beginAt p) [] :=
    .start (reached p)
  have failed := Flow.failed entered path
  exact ⟨p,trace,built,by rw [(exactFile span).1]; exact whereAt,
    failed,fun safe => Vetting.incompatible safe failed⟩

-- Use zero-based coordinates to distinguish repeated identical lines.
theorem locations :
    badAccess.mapM (fun fs => (blame fs).map fun r => (r.text,r.left)) =
      some [("c.inner.data[0]",22,16),("delete(x.second)",18,4),("s[1]",16,4),
        ("delete(c.inner.data)",22,4),("delete(saved)",8,4),("delete(r.first)",11,4)] := by
  unfold badAccess
  iterate 6
    apply consCase
    · decide +kernel
  rfl

theorem noBadEvidence {fs pin} (hit : blame fs = some pin) :
    (inspectSource host (input fs .build) 250).isNone := by
  obtain ⟨p,_,chosen,_,_,bad⟩ := realAccess hit
  cases result : inspectSource host (input fs .build) 250 with
  | none => rfl
  | some report =>
    obtain ⟨_,selected,reviewed⟩ := Option.bind_eq_some_iff.mp result
    rw [chosen] at selected
    cases selected
    exact (bad (proper reviewed).1).elim

theorem rejectedAtAccess :
    badAccess.all (fun fs => (inspectSource host (input fs .build) 250).isNone) := by
  apply List.all_eq_true.mpr
  intro fs mem
  obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp mem
  have seen := (Origins.position locations).2 i
  have lt := (List.getElem?_eq_some_iff.mp here).choose
  rw [(Origins.position locations).1] at lt
  rw [here,Option.bind_some,List.getElem?_eq_getElem lt] at seen
  obtain ⟨_,ok,_⟩ := Option.map_eq_some_iff.mp seen
  exact noBadEvidence ok

-- Check the entire execution actually returned. A failed extraction
-- also gives no diagnostic, but cannot count as a completed caller.
theorem noCallerFault :
    [quiet,quietSwap].all (fun fs =>
      (blame fs).isNone && ((program host (input fs .build)).any fun p =>
        (Flow.finish (m := (project p).machine) 250 (beginAt p)).any fun result =>
          result.result == .returned [])) := by
  decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Products.Tests
