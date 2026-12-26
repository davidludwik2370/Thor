import P3GatherCases
import P3ConstantDelivery

namespace Production.Standard.Packages.Constructed
open PartC Flow
open Reviewed.OrdinaryTests (Setup Result fromTrial refused)
open RequestTests (host)
open Reviewed.Tests (ask prepared)
open Calls.Tests (supports)
set_option autoImplicit false

variable {t : Tools} {more : Source} {a ab ar : Attempt}

theorem delivered (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw sequence :=
  fromTrial live correct setup

theorem associations (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar keyed) : Result t a ab ar keyed mapped :=
  fromTrial effects correct setup

theorem spread (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar flat) : Result t a ab ar flat flattened :=
  fromTrial unpack correct setup

theorem fixedHeader (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar fixed) : refused t a ab ar fixed [issue] :=
  Sequences.denied denied correct setup

-- A failure path constrains a verdict even if checking the remainder
-- of the project exceeds the search budget. Do not assume the analysis
-- can prove every such execution unsafe.
theorem witnessed {s : String} {jobs steps trace}
    (witness : Owned.path s jobs steps = some trace)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t s .vet) :
    ∃ y r n report, Client.Exit t.processor a (ask s .vet) (.done y) r n ∧
      r.reports = [report] ∧ report.verdict ≠ .safe := by
  obtain ⟨b,proof,selected⟩ := Owned.sourceFault witness
  have good := selected t.equipment more .vet (by simp) ready
  have req : Client.Request (ask s .vet) (prepared s .vet).command .vet := ⟨rfl,rfl,rfl⟩
  have checkedReport := verification (a := a) (opt := (prepared s .vet).settings host)
    (b := b) correct fair (by rw [platform]; exact good) req
  obtain ⟨y,r,n,report,exit,shown,_,_,alternative⟩ := checkedReport
  exact ⟨y,r,n,report,exit,shown,alternative _ proof⟩

theorem unsafeReport {s : String} (which : s = staleSet ∨ s = staleSource ∨ s = staleMap)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t s .vet) :
    ∃ y r n report, Client.Exit t.processor a (ask s .vet) (.done y) r n ∧
      r.reports = [report] ∧ report.verdict ≠ .safe := by
  rcases which with rfl | rfl | rfl
  · exact witnessed expiredSet correct platform fair ready
  · exact witnessed expiredSource correct platform fair ready
  · obtain ⟨trace,hit,_⟩ := Option.bind_eq_some_iff.mp expiredMap
    exact witnessed hit correct platform fair ready

end Production.Standard.Packages.Constructed
