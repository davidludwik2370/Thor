import P3Ordinary
import P3RowExecutionTests

namespace Production.Standard.Reviewed.OrdinaryTests
open PartC
open Tests (prepared ask)
open RequestTests (host)
open Calls.Tests (supports)
open Packages.RowResults (demo saved)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

variable {t : Tools} {more : Flow.Source} {a ab ar : Attempt} {text : String}

structure Setup (t : Tools) (a ab ar : Attempt) (text : String) : Prop where
  vet : supports t text .vet
  build : supports t text .build
  run : supports t text .run
  vetHost : a.platform = host
  buildHost : ab.platform = host
  runHost : ar.platform = host
  vetFair : Schedule.Fair a.choices
  buildFair : Schedule.Fair ab.choices
  runFair : Schedule.Fair ar.choices

def both (t : Tools) (a ab ar : Attempt) (text : String) :=
  Products t a ab ar (ask text .vet) (ask text .build) (ask text .run)
    (prepared text .run).command

def refused (t : Tools) (a ab ar : Attempt) (text : String) (causes : List Cause) :=
  Denial t a (ask text .vet) causes ∧ Denial t ab (ask text .build) causes ∧
    Denial t ar (ask text .run) causes

theorem fromBytes {decision}
    (correct : Correct (standard t.equipment more) t) (ok : Setup t a ab ar text)
    (inputs : Packages.Calibration.loaded text)
    (evidence : standard t.equipment more host (ask text .vet) =
      some ((prepared text .vet).settings host,decision)) :
    match decision with
    | .valid b => both t a ab ar text b
    | .invalid c cs => refused t a ab ar text (c::cs) := by
  have initial := Packages.Calibration.entry (env := t.equipment) (act := .vet)
    inputs (by simp) ok.vet
  have sameBuild : Same t.equipment host (ask text .vet) (ask text .build)
      (prepared text .vet) (prepared text .build) :=
    ⟨initial,Packages.Calibration.entry inputs (by simp) ok.build,rfl,rfl⟩
  have sameRun : Same t.equipment host (ask text .vet) (ask text .run)
      (prepared text .vet) (prepared text .run) :=
    ⟨initial,Packages.Calibration.entry inputs (by simp) ok.run,rfl,rfl⟩
  obtain ⟨_,same,finite⟩ := (domain (more := more)).mp (show
    (standard t.equipment more host (ask text .vet)).isSome by rw [evidence]; rfl)
  cases Option.some.inj (initial.1.symm.trans same.1)
  rw [← ok.vetHost] at sameBuild sameRun evidence finite
  have result := ordinary (a := a) (ab := ab) (ar := ar)
    (c := (prepared text .vet).command) (d := (prepared text .build).command)
    (e := (prepared text .run).command) correct ok.vetFair
    (ok.buildHost.trans ok.vetHost.symm) (ok.runHost.trans ok.vetHost.symm)
    ok.buildFair ok.runFair sameBuild sameRun ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ finite
  rcases result with ⟨c,cs,same,blocked⟩ | ⟨b,same,delivered⟩
  · cases (Prod.mk.inj (Option.some.inj (evidence.symm.trans same))).2
    exact blocked
  · cases (Prod.mk.inj (Option.some.inj (evidence.symm.trans same))).2
    exact delivered

theorem twoAppends (correct : Correct (standard t.equipment more) t)
    (ok : Setup t a ab ar saved) :
    ∃ b, both t a ab ar saved b ∧ Vetting.Safe b.memory ∧
      ∀ args stdin, Flow.Returns b args stdin [Blocks.newline 17] []
        {Literal.initial with external := stdin} := by
  obtain ⟨hs,paths,found,ne,outcomes⟩ := Packages.RowResults.full Packages.RowResults.correlated
  have picked := Packages.RowResults.selected found (env := t.equipment) more (act := .vet)
    (by simp) ok.vet
  have seen : Packages.Calibration.loaded saved := by decide +kernel
  exact ⟨_,fromBytes correct ok seen picked,
    Contracts.Rows.Caller.allPaths (e := Contracts.Rows.Caller.invoke hs) ne
      (fun xs m => ⟨_,_,outcomes xs m⟩),
    Contracts.Rows.Caller.uniform (hs := hs) 100 ne outcomes⟩

def duplicate := Packages.Tests.substitute demo "delete(saved)" "delete(data)"

theorem transferError (correct : Correct (standard t.equipment more) t)
    (ok : Setup t a ab ar duplicate) :
    refused t a ab ar duplicate
      [⟨"check","contract-take",("/p/main.thor",650,654),[("/p/main.thor",579,602)]⟩] := by
  have picked := Packages.RowExample.refused Packages.RowResults.afterTake
    (env := t.equipment) more (act := .vet) (by simp) ok.vet
  have seen : Packages.Calibration.loaded duplicate := by decide +kernel
  exact fromBytes correct ok seen picked

end Production.Standard.Reviewed.OrdinaryTests
