import P3ServiceCases
import P3ConstantDelivery
import P3DefinitionCoverage

namespace Production.Standard.Packages.Services
open PartC Flow
open Reviewed.OrdinaryTests (Setup Result fromTrial refused)
open RequestTests (host)
open Reviewed.Tests (ask prepared)
open Calls.Tests (supports)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 95000000

variable {t : Tools} {more : Source} {a ab ar : Attempt}

-- No matter how the remaining source definitions are supplied, all
-- three entry points select the same answers for the library examples.
theorem independent {env : Scope.Equipment} {s : String} {act : ThorShipPlan.Action}
    (which : s = raw ∨ s = picks) (cmd : act ∈ [.build,.run,.vet])
    (ready : env host (Scope.profile host (prepared s act).command)) :
    Reviewed.Coverage.Fixed env host (ask s act) := by
  intro before after
  rcases which with rfl | rfl
  · obtain ⟨g,ok⟩ := Calibration.full worked
    rw [ok.verdict before cmd ready,ok.verdict after cmd ready]
  · obtain ⟨g,ok⟩ := Calibration.full names
    rw [ok.verdict before cmd ready,ok.verdict after cmd ready]

theorem delivered (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw output :=
  fromTrial worked correct setup

theorem qualified (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar picks) : Result t a ab ar picks pickOutput :=
  fromTrial names correct setup

theorem invalidGroup (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar wrong) :
    refused t a ab ar wrong [Formatting.issue "format-helpers" 58 88] :=
  Sequences.denied (s := wrong) denied correct setup

theorem unsafeReport (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t stale .vet) :
    ∃ y s n report, Client.Exit t.processor a (ask stale .vet) (.done y) s n ∧
      s.reports = [report] ∧ report.verdict ≠ .safe := by
  obtain ⟨b,proof,selected⟩ := Owned.sourceFault readAfterRelease
  have good := selected t.equipment more .vet (by simp) ready
  have req : Client.Request (ask stale .vet) (prepared stale .vet).command .vet := ⟨rfl,rfl,rfl⟩
  have checkedReport := verification (a := a) (opt := (prepared stale .vet).settings host)
    (b := b) correct fair (by rw [platform]; exact good) req
  obtain ⟨y,s,n,r,exit,shown,_,_,alternative⟩ := checkedReport
  exact ⟨y,s,n,r,exit,shown,alternative _ proof⟩

end Production.Standard.Packages.Services
