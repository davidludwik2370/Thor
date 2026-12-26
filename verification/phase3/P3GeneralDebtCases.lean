import P3GeneralDebtCalls
import P3GeneralTraceWholeCases
import P3GeneralTraceQualifierCases
import P3GeneralTracePermissionCases

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Accounting.Tests
open PartC Control Lifetime Packages.Replay General.Reference.Surface.Tests
open Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
open RequestTests (host)
open General.Reference.ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 210000000
open Agreement
def examples : List Files :=
  [ct_moved,ct_owned,ct_direct,ct_ret,ct_deferred,ct_inner,ct_conditional,
    ct_negative,ct_two,ct_unused,ct_noalloc,ct_relay,ct_discard]

def counted (fs : Files) : Option Nat := do
  let r ← examine fs
  guard (validated r)
  return (r.frames.filter (fun x => x.unit.summary.isSome)).length

-- Count dynamic entries. A missing frame cannot satisfy the test by
-- making its contract obligations vacuous.
theorem visits : examples.mapM counted = some [2,2,2,1,1,1,1,1,2,0,1,2,1] := by
  decide +kernel

theorem semanticEvidence {fs} (member : fs ∈ examples) :
    ∃ r, examine fs = some r ∧
      (∀ x ∈ r.frames, Claim x) ∧ General.Reference.Surface.Tests.Obligations fs r.receipt.answer := by
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨length,atIndex⟩ := Origins.position visits
  have within := (List.getElem?_eq_some_iff.mp pos).choose
  rw [length] at within
  have found := atIndex i
  rw [pos,List.getElem?_eq_getElem within,Option.bind_some] at found
  obtain ⟨r,selected,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,good,_⟩ := Option.bind_eq_some_iff.mp rest
  have ok : validated r := by simpa [guard,failure] using good
  obtain ⟨_,_,ran⟩ := (checked (api := api) (required := requested) (host := host)
    (req := input fs .build) (fuel := 1600) selected).1
  have enabled : examples.all (fun src => !src.isEmpty && modes.all (loaded src)) := by decide +kernel
  have file := List.all_eq_true.mp enabled fs member
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at file
  have ne : fs ≠ [] := by
    intro empty
    have nonempty := file.1
    rw [empty] at nonempty
    contradiction
  exact ⟨r,selected,fun _ mem => each ran ok mem,command ne file.2 selected⟩

end Production.Standard.General.History.SourcePlace.Calls.Replay.Accounting.Tests
