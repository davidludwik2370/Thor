import ThorFamilyAnswers

/- The project observer looks names up forwards, backwards, then at
   alternating sites. Prove the whole trace, including misses and repeats.
   The first theorem needs no passing project verification report. -/
namespace ThorFamilySchedule
open ThorFamilyTargets (Observation expected predicted)
open ThorFamilyRegistry (wire)
open ThorFamilyDeclarations (catalog)
open ThorFamilyProject (project)
open ThorFamilyCatalog (image)
open ThorFrontProject (replay order sites answers Answers resolve)
open ThorScalar (admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def schedule {α : Type} (xs : List α) :=
  xs ++ xs.reverse ++ xs.zipIdx.filterMap fun (x,i) => if i % 2 == 0 then some x else none

theorem mapped {α β : Type} (xs : List α) (f : α → β) :
    (schedule xs).map f = schedule (xs.map f) := by
  simp only [schedule,List.map_append,List.map_reverse,List.map_filterMap,List.zipIdx_map,
    List.filterMap_map]
  congr 2
  funext ⟨x,i⟩
  by_cases h : i % 2 = 0 <;> simp [h]

def record (a : Observation) := ((0,a.1),a.2.2)

def trace (lib : Bool) (f : ThorScalar.File) : Answers := schedule (((expected lib f).map predicted).map record)

theorem sequential (lib f) :
    answers (catalog lib f) (project lib f) (sites (project lib f)) =
      (ThorFamilyTargets.observe lib f 0 (wire lib f)).map record := by
  let rows := (wire lib f).zipIdx
  have eq : sites (project lib f) = rows.filterMap (fun (r,n) =>
      if ["Ident","PolyType","Selector"].contains r.kind then some (0,n) else none) := by
    simp only [sites,ThorFamilyProject.project,ThorSemanticScope.project,ThorFamilyFrontend.project,
      List.map_cons,List.map_nil,List.zipIdx_cons,List.zipIdx_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Option.map_some,Option.toList_some]
    rfl
  rw [answers,eq,ThorFamilyTargets.observe,List.map_filterMap,List.map_filterMap]
  congr 1
  funext ⟨r,n⟩
  by_cases h : ["Ident","PolyType","Selector"].contains r.kind = true <;> simp only [h] <;> rfl

theorem exactTrace {lib f} (ok : admissible lib f) :
    replay (catalog lib f) (project lib f) = trace lib f := by
  rw [trace,← ThorFamilyTargets.complete ok,← sequential]
  exact mapped (sites (project lib f)) (fun k => (k, resolve (catalog lib f) (project lib f) k))

theorem both {lib f a b w ns p} (ok : admissible lib f)
    (verified : ThorFrontUnified.verify (image lib f) "input" [] a b = some (w,ns,p)) :
    a.data.trace = trace lib f ∧ b.data.trace = trace lib f := by
  have ⟨chk,idx,left,right,_⟩ := ThorFrontUnified.components verified
  have computed := ThorFrontClosure.fromReport chk
  have disk : ThorFrontDiscovery.valid (image lib f) = true := rfl
  simp only [ThorFrontClosure.compute,disk,guard,ite_true,Option.pure_def,Option.bind_eq_bind,
    Option.bind_some,ThorFamilyCatalog.packages ok,ThorFamilyCatalog.headers ok,
    ThorFamilyDeclarations.read ok,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at computed
  obtain ⟨v,built,_,_,rfl,_⟩ := computed
  have same : v.catalog = catalog lib f := by
    simp only [ThorFrontCatalog.assemble,bind,Option.bind_eq_some_iff] at built
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := built
    cases eq
    rfl
  rw [same,ThorSemanticScope.indexed (ThorFamilyFrontend.indexed ok)] at idx
  cases idx
  rw [left,right,same]
  exact ⟨exactTrace ok,exactTrace ok⟩

end ThorFamilySchedule
