import P3DeclIndex
import P3OutputDecode

/- The warning stream from Project::run_backend. Capture severity, positions
   and messages before presentation. Missing fields must not collide with
   an empty filename, offset zero or an empty message at that location. -/
namespace Production.Delivery.Child
open PartC Routing
open ThorShipCall (Call)
open Output (Json)
set_option autoImplicit false

namespace Report

structure Location where
  file : Option String := none
  offset : Option Nat := none
  stop : Option Nat := none
  deriving DecidableEq

def Location.read (p : Json) : Location :=
  ⟨(p.field "file").text,(p.field "offset").index,(p.field "end_offset").index⟩

def Location.source (s : Site) : Location := ⟨some s.1,some s.2.1,some s.2.2⟩

def Location.site (p : Location) : Site :=
  (p.file.getD "",p.offset.getD 0,p.stop.getD (p.offset.getD 0))

structure Entry where
  level : Option String := none
  stage : Option String := none
  code : Option String := none
  atSite : Location := {}
  related : List Location := []
  messages : Option (List (Option String)) := none
  certainty : Option String := none
  reason : Option String := none
  help : Option String := none
  hasFix : Bool := false
  deriving DecidableEq

def Entry.read (j : Json) : Entry where
  level := (j.field "type").text
  stage := (j.field "stage").text
  code := (j.field "code").text
  atSite := .read (j.field "pos")
  related := ((j.field "related").list.getD []).map fun r => .read (r.field "pos")
  messages := (j.field "msgs").list.map (·.map Json.text)
  certainty := (j.field "certainty").text
  reason := (j.field "reason").text
  help := (j.field "help").text
  hasFix := match j with | .object xs => xs.any (·.1 == "fix") | _ => false

def Entry.lines (e : Entry) := (e.messages.getD []).filterMap id

def Entry.notice (e : Entry) : Notice :=
  ⟨e.stage.getD "",e.code.getD "",e.atSite.site,e.related.map Location.site,
    String.intercalate "\n" e.lines⟩

def recovered (l : Local) (j : Json) : Entry where
  level := some "warning"
  stage := (j.field "stage").text
  atSite := .source l.original
  messages := some [some ("'" ++ l.name ++ "' declared but not used")]

structure Batch where
  warnings : List Entry := []
  remaining : List Entry := []
  deriving DecidableEq

def partition (b : Bundle) (idx : Index) : List Json → Batch
  | [] => {}
  | j::js =>
    let tail := partition b idx js
    match candidate b idx (Output.project j) with
    | some l => {tail with warnings := recovered l j :: tail.warnings}
    | none => {tail with remaining := Entry.read j :: tail.remaining}

-- Collision / serial attempts never enter the loop over unused locals.
-- Fatal warnings stop another repair but still get their original spans.
def collect (raw : Bool) (c : Call) (r : Capture) (b : Bundle) (idx : Index)
    (doc : Json) : Batch :=
  let js := doc.items.getD []
  if !raw && !strict c && choose raw c r (Output.rows doc) == .finished &&
      r.status != .exit 0 then partition b idx js
  else {remaining := js.map Entry.read}

def Batch.entries (p : Batch) := p.warnings ++ p.remaining

theorem counted (b : Bundle) (idx : Index) (js : List Json) :
    (partition b idx js).entries.length = js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [Batch.entries,List.length_append] at ih ⊢
    simp only [partition,List.length_cons]
    split <;> simp only [List.length_cons] <;> omega

theorem original {b idx js e} (kept : e ∈ (partition b idx js).warnings) :
    ∃ j ∈ js, ∃ l, candidate b idx (Output.project j) = some l ∧
      e = recovered l j ∧ e.atSite.site = l.original ∧ e.level = some "warning" := by
  induction js with
  | nil => contradiction
  | cons j js ih =>
    simp only [partition] at kept
    split at kept
    · rename_i l matchSite
      rcases List.mem_cons.mp kept with rfl | later
      · exact ⟨j,List.mem_cons_self,l,matchSite,rfl,rfl,rfl⟩
      · obtain ⟨k,mem,rest⟩ := ih later
        exact ⟨k,List.mem_cons_of_mem j mem,rest⟩
    · obtain ⟨k,mem,rest⟩ := ih kept
      exact ⟨k,List.mem_cons_of_mem j mem,rest⟩

end Report
end Production.Delivery.Child
