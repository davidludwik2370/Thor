import P3ZipCases
import P3ConstantDelivery

namespace Production.Standard.Packages.Columns
open PartC Flow
open Reviewed.OrdinaryTests (Setup Result fromTrial refused)
open RequestTests (host)
open Reviewed.Tests (ask prepared)
open Calls.Tests (supports)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 95000000

variable {t : Tools} {more : Source} {a ab ar : Attempt}

theorem delivered (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw output :=
  fromTrial fresh correct setup

theorem aliased (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar overlap) : Result t a ab ar overlap (lines ["22","22","4"]) :=
  fromTrial shared correct setup

theorem denied {lhs : String} (kind : lhs = "z.right[0]" ∨ lhs = "z[0].right")
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar (edit lhs)) : refused t a ab ar (edit lhs) [issue] := by
  apply Sequences.denied (s := edit lhs) _ correct setup
  rcases kind with rfl | rfl
  · exact columnDenied
  · exact rowDenied

theorem unsafeReport (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t stale .vet) :
    ∃ y s n report, Client.Exit t.processor a (ask stale .vet) (.done y) s n ∧
      s.reports = [report] ∧ report.verdict ≠ .safe := by
  obtain ⟨b,proof,selected⟩ := Owned.sourceFault firstRead
  have good := selected t.equipment more .vet (by simp) ready
  have req : Client.Request (ask stale .vet) (prepared stale .vet).command .vet := ⟨rfl,rfl,rfl⟩
  have checkedReport := verification (a := a) (opt := (prepared stale .vet).settings host)
    (b := b) correct fair (by rw [platform]; exact good) req
  obtain ⟨y,s,n,r,exit,shown,_,_,alternative⟩ := checkedReport
  exact ⟨y,s,n,r,exit,shown,alternative _ proof⟩

end Production.Standard.Packages.Columns
