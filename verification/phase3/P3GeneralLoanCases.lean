import P3GeneralLoanVisits
import P3GeneralDebtCalls
import P3GeneralTraceWholeCases
import P3GeneralTraceQualifierCases
import P3GeneralTracePermissionCases

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Loans.Tests
open PartC Control Lifetime Packages.Replay General.Reference.Surface.Tests
open Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
open RequestTests (host)
open General.Reference.ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 210000000

def files : List Files :=
  [ct_read,ct_write,ct_both,ct_alias,ct_exclusive,ct_view,ct_cross,ct_protect,
    ct_nested,capped,cappedPair,lockedOne,lockedTwo,Replay.Tests.whole,Replay.Tests.full]

def counted (fs : Files) : Option Nat := do
  let r ← examine fs
  guard (accepted r && Accounting.validated r)
  return (r.frames.filter (fun x => x.unit.summary.isSome)).length

-- Count dynamic entries. A missing frame cannot satisfy the test by
-- making its contract obligations vacuous.
theorem visits : files.mapM counted = some [1,2,1,2,2,1,2,1,4,4,2,1,3,1,1] := by
  decide +kernel

theorem semanticEvidence {fs} (member : fs ∈ files) :
    ∃ r, examine fs = some r ∧
      (∀ x ∈ r.frames, Evidence x ∧ Accounting.Claim x) ∧ General.Reference.Surface.Tests.Obligations fs r.receipt.answer := by
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨length,atIndex⟩ := Origins.position visits
  have within := (List.getElem?_eq_some_iff.mp pos).choose
  rw [length] at within
  have found := atIndex i
  rw [pos,List.getElem?_eq_getElem within,Option.bind_some] at found
  obtain ⟨r,selected,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,good,_⟩ := Option.bind_eq_some_iff.mp rest
  have ok : accepted r ∧ Accounting.validated r := by simpa [guard,failure] using good
  obtain ⟨_,_,ran⟩ := (checked (api := api) (required := requested) (host := host)
    (req := input fs .build) (fuel := 1600) selected).1
  have enabled : files.all (fun src => !src.isEmpty && modes.all (loaded src)) := by decide +kernel
  have file := List.all_eq_true.mp enabled fs member
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at file
  have ne : fs ≠ [] := by
    intro empty
    have nonempty := file.1
    rw [empty] at nonempty
    contradiction
  exact ⟨r,selected,fun _ mem => ⟨allFrames ran ok.1 mem, Accounting.each ran ok.2 mem⟩,command ne file.2 selected⟩

end Production.Standard.General.History.SourcePlace.Calls.Replay.Loans.Tests
