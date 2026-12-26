import BuildExit
import P3RevisionLink

namespace Production.Standard.Final.Audit.ExitCases
open Boundary.Correspondence
open PartC (Input Tree)
set_option autoImplicit false

open BuildExit in
theorem buildDelivery (i : Origins.Prepared) (fs : Tree) :
    Retained input i command published fs ↔ kept fs := by
  constructor
  · intro h
    exact h.1 accepted.1 binary (List.mem_singleton_self _)
  · intro h
    refine ⟨fun _ b hb => ?_,fun allow => ?_⟩
    · rw [accepted.2.2.1] at hb
      cases List.mem_singleton.mp hb
      exact h
    · have denied : Corrections.permits input command = false := by decide +kernel
      rw [denied] at allow
      contradiction

open BuildExit in
theorem buildControls (i : Origins.Prepared) :
    Retained input i command published present ∧
    ¬Retained input i command published [] ∧
    ¬Retained input i command published changed ∧
    ¬Retained input i command published (present ++ present) ∧
    ¬Retained input i command published [("/other/p",[65])] := by
  simp only [buildDelivery,kept]
  decide +kernel

def applyCmd : Argv.Command := ⟨.vet,".",[⟨"--apply",none⟩],[],[]⟩
def input : Input := ⟨"/p",["vet","--apply","."],[],[],fun
  | .file "/p" "a.thor" => some (.data [65])
  | .file "/p" "b.thor" => some (.data [66])
  | _ => none⟩
def prepared : Origins.Prepared :=
  ⟨"/p",[],[],applyCmd,.single "/p" "a.thor",
   [⟨"/p","a.thor",[65]⟩,⟨"/p","b.thor",[66]⟩]⟩
def updated : Native.SourceWrite := ⟨"/p","a.thor",[65],[67]⟩
def record : Native.Record := {sourceWrites := [updated]}
def before : Tree := [("/p/a.thor",[65]),("/p/b.thor",[66])]
def after : Tree := [("/p/a.thor",[67]),("/p/b.thor",[66])]
def ok := Retained input prepared applyCmd

theorem request : Argv.parse input.argv = some applyCmd ∧ Corrections.edited input applyCmd := by
  decide +kernel

theorem editRule (log : Native.Record) (fs : Tree) :
    ok log fs ↔
    (∀ e ∈ log.sourceWrites, External.bytesAt fs (Origins.key e.dir e.file) = some e.updated) ∧
    ∀ e ∈ prepared.entries, ∃ data,
      (Corrections.revised input log.sourceWrites).source (.file e.dir e.name) = some (.data data) ∧
      External.bytesAt fs (Origins.key e.dir e.name) = some data := by
  exact ⟨fun h => h.2 rfl,fun h => ⟨fun r => (by cases r.2.2),fun _ => h⟩⟩

theorem positives : ok record after ∧ ok {} before := by
  simp only [editRule,prepared,record,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,false_implies,implies_true,true_and]
  refine ⟨⟨?_,⟨[67],rfl,?_⟩,⟨[66],rfl,?_⟩⟩,⟨⟨[65],rfl,?_⟩,⟨[66],rfl,?_⟩⟩⟩ <;> decide +kernel

theorem missingOrChanged (fs : Tree)
    (bad : External.bytesAt fs (Origins.key "/p" "a.thor") ≠ some [67]) : ¬ok record fs :=
  fun h => bad (((editRule record fs).mp h).1 updated (List.mem_singleton_self _))

theorem companion (fs : Tree) (bad : External.bytesAt fs (Origins.key "/p" "b.thor") ≠ some [66]) :
    ¬ok record fs := by
  intro h
  obtain ⟨data,src,final⟩ := ((editRule record fs).mp h).2 ⟨"/p","b.thor",[66]⟩ (by simp [prepared])
  change some (ThorShipReads.Value.data [66]) = some (.data data) at src
  cases src
  exact bad final

theorem editControls :
    ¬ok record before ∧ ¬ok record [] ∧ ¬ok record (after ++ after) ∧
    ¬ok record [("/p/a.thor",[67])] ∧
    ¬ok record [("/p/a.thor",[67]),("/p/b.thor",[68])] ∧ ¬ok {} after := by
  refine ⟨missingOrChanged _ (by decide +kernel),missingOrChanged _ (by decide +kernel),
    missingOrChanged _ (by decide +kernel),companion _ (by decide +kernel),
    companion _ (by decide +kernel),?_⟩
  intro h
  obtain ⟨data,src,final⟩ := ((editRule {} after).mp h).2 ⟨"/p","a.thor",[65]⟩ (by simp [prepared])
  change some (ThorShipReads.Value.data [65]) = some (.data data) at src
  cases src
  exact (by decide +kernel : External.bytesAt after (Origins.key "/p" "a.thor") ≠ some [65]) final

end Production.Standard.Final.Audit.ExitCases
