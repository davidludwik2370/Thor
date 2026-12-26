import ThorFamilyReviewRoles
import ThorFamilyRead
import ThorSemanticProgram

/- Prove the negative part of request selection over the entire parsed
   file. An identifier spelled "contract" is not a contract attribute.
   This uses the absence of a field role, including under @(export). -/
namespace ThorFamilyReviewSites
open ThorFamilyRegistry (wire input)
open ThorFamilyRead (wireEq kindEq)
open ThorFamilyReader (file)
open ThorFamilyRows (body binding header entry)
open ThorFamilyReviewRoles (excludes)
open ThorIndexFrontend (Row normalize)
open ThorFrontResolve (links edge)
open ThorSemanticSites (directWrites directError)
open ThorSemanticProgram (marked)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def plain (r : Row) :=
  r.kind != "Assignment" && r.kind != "Comprehension" && excludes "field" r.wire.roles

theorem locals (p x xs i up) : (body p x xs i up).all plain = true := by
  induction xs generalizing p x i with
  | nil => rfl
  | cons a xs ih =>
    rw [body,List.all_append,ih]
    rfl

theorem allRows (lib f) : (wire lib f).all plain = true := by
  have head : (header lib f).all plain = true := by cases lib <;> rfl
  rw [wire,input,ThorFamilyWire.resolved,ThorFamilyRows.rows,
    List.all_append,List.all_append,head,locals]
  cases lib <;> rfl

theorem noField (lib f i) : edge (file lib f).l i "field" = none := by
  change edge (links (input lib f)) i "field" = none
  rw [edge]
  cases hit : (wire lib f)[i]? with
  | none =>
    have width : (links (input lib f)).length = (wire lib f).length := by
      simp only [links,ThorFrontResolve.enumerate_eq,normalize,List.length_map,List.length_zipIdx]
      rfl
    rw [List.getElem?_eq_none (by rw [width]; exact List.getElem?_eq_none_iff.mp hit)]
    rfl
  | some r =>
    have h := List.all_eq_true.mp (allRows lib f) r (List.mem_of_getElem? hit)
    simp only [plain,Bool.and_eq_true_iff,bne_iff_ne] at h
    rw [ThorFamilyRoles.link (p:=input lib f) rfl hit h.1.2,Option.bind_some]
    exact ThorFamilyReviewRoles.resolved _ h.2

theorem unmarked (lib f d) : marked (file lib f) d = false := by
  apply List.any_eq_false.mpr
  intro a _
  simp [noField]

theorem noAssignments (lib f i) : ThorSemanticSites.kind (file lib f) i ≠ "Assignment" := by
  rw [kindEq,ThorFrontFrames.tag]
  cases hit : (wire lib f)[i]? with
  | none => decide
  | some r =>
    have h := List.all_eq_true.mp (allRows lib f) r (List.mem_of_getElem? hit)
    simp only [plain,Bool.and_eq_true_iff,bne_iff_ne] at h
    exact h.1.1

theorem destinations (lib f) : directWrites (file lib f) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro n _
  simp [noAssignments]

theorem permission (lib f) : directError (file lib f) = none := by
  rw [directError,destinations]
  rfl

end ThorFamilyReviewSites
