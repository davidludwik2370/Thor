import P3RichCases
import P3ConstantDelivery

namespace Production.Standard.Packages.Formatting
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
  fromTrial worked correct setup

theorem unreleased (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar named) :
    refused t a ab ar named [issue "fn-named" 49 50] :=
  Sequences.denied (s := named) outstanding correct setup

theorem invalidWidth (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar (bad "{42:{false}d}")) :
    refused t a ab ar (bad "{42:{false}d}") [issue "format-fields" 74 79] :=
  Sequences.denied (s := bad "{42:{false}d}") wrongWidth correct setup

theorem outer (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar helpers) : Result t a ab ar helpers helperOutput :=
  fromTrial forwarded correct setup

theorem borrowedParameter (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar param) :
    refused t a ab ar param [borrowed 35 41 21 22] :=
  Sequences.denied (s := param) parameter correct setup

theorem borrowedText (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar literal) :
    refused t a ab ar literal [borrowed 32 38 48 54] :=
  Sequences.denied (s := literal) constant correct setup

theorem missedTransfer (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar factory) :
    refused t a ab ar factory [issue "fn-named" 82 83] :=
  Sequences.denied (s := factory) unclaimed correct setup

theorem unsafeReport (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t stale .vet) :
    ∃ y s n report, Client.Exit t.processor a (ask stale .vet) (.done y) s n ∧
      s.reports = [report] ∧ report.verdict ≠ .safe := by
  obtain ⟨b,proof,selected⟩ := Owned.sourceFault observed
  have good := selected t.equipment more .vet (by simp) ready
  have req : Client.Request (ask stale .vet) (prepared stale .vet).command .vet := ⟨rfl,rfl,rfl⟩
  have checkedReport := verification (a := a) (opt := (prepared stale .vet).settings host)
    (b := b) correct fair (by rw [platform]; exact good) req
  obtain ⟨y,s,n,r,exit,shown,_,_,alternative⟩ := checkedReport
  exact ⟨y,s,n,r,exit,shown,alternative _ proof⟩

end Production.Standard.Packages.Formatting
