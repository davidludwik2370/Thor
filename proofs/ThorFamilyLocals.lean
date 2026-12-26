import ThorFamilyRegistry

namespace ThorFamilyLocals
open ThorIndexFrontend
open ThorFrontFrames
open ThorFrontResolve (Binding links ids edge)
open ThorFamilyRoles
open ThorFamilyRegistry
open ThorFamilyRows (binding body)
open ThorFamilyLex (next)
open ThorScalar (Bytes Step well)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def locals : Nat → Nat → List Step → List Binding
  | _,_,[] => []
  | up,i,a::as => ⟨up,i,i+1,label a.localName⟩::locals up (i+5) as

def lineLinks (i : Nat) : Edges Nat :=
  ⟨[],[("attributes",[]),("names",[i+1]),("values",[i+2])]⟩

theorem line {lib f p x a i up} (order : ThorFrontRoles.Ordered (wire lib f))
    (site : Segment (wire lib f) i (binding p x a i up)) :
    (links (input lib f))[i]? = some (lineLinks i) ∧
    (links (input lib f))[i+2]? = some ⟨[("left",i+3),("right",i+4)],[]⟩ := by
  have d := site.get 0 rfl
  have n := site.get 1 rfl
  have v := site.get 2 rfl
  have lit := site.get 3 rfl
  have arg := site.get 4 rfl
  have first := adjacent order n rfl
  simp only [ThorFamilyRows.ident] at first
  have value := second order n v rfl (by
    simp [ThorFamilyRows.ident,ThorFrontParse.extent,ThorFamilyWords.token]; omega)
  have left := adjacent (o:=i+2) order lit rfl
  have right := second (o:=i+2) order lit arg rfl (by
    simp [ThorFamilyRows.ident,ThorFrontParse.extent,ThorFamilyWords.token]; omega)
  simp only [ThorFamilyRows.ident] at right
  constructor
  · refine (link (w:=wire lib f) (p:=input lib f) rfl d (by simp)).trans ?_
    simp only [Nat.add_zero,resolveEdges,List.map_cons,List.map_nil,List.filterMap_cons,first,value,
      List.filterMap_nil]
    rfl
  · refine (link (w:=wire lib f) (p:=input lib f) rfl v (by simp)).trans ?_
    simp only [resolveEdges,List.filterMap_cons,left,right,List.filterMap_nil]
    rfl

theorem last {lib f p x i up} (order : ThorFrontRoles.Ordered (wire lib f))
    (site : Segment (wire lib f) i (body p x [] i up)) :
    (links (input lib f))[i]? = some ⟨[],[("values",[i+1])]⟩ := by
  have r := site.get 0 rfl
  have n := site.get 1 rfl
  have first := adjacent order n rfl
  simp only [ThorFamilyRows.ident] at first
  refine (link (w:=wire lib f) (p:=input lib f) rfl r (by simp)).trans ?_
  simp only [Nat.add_zero,resolveEdges,List.map_cons,List.map_nil,List.filterMap_cons,first,List.filterMap_nil]
  rfl


theorem registrations {lib f p x xs used i up} (order : ThorFrontRoles.Ordered (wire lib f))
    (active : opensAt (wire lib f) up) (ok : well used xs)
    (site : Segment (wire lib f) i (body p x xs i up)) :
    scan (wire lib f) (links (input lib f)) i (xs.length*5+2) = locals up i xs := by
  induction xs generalizing used p x i with
  | nil =>
    have a := quiet (site.get 0 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
    have b := quiet (site.get 1 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
    simp only [Nat.add_zero] at a
    simp only [scan,List.length_nil,Nat.zero_mul,Nat.zero_add,List.range'_succ,List.range'_zero,
      List.flatMap_cons,a,b]; rfl
  | cons a as ih =>
    simp only [well,Bool.and_eq_true_iff] at ok
    rw [body] at site
    have ⟨here,rest⟩ := site.split
    have names : ids (links (input lib f)) i = [i+1] := by
      rw [ids,(line order here).1]; rfl
    have d := here.get 0 rfl
    simp only [Nat.add_zero] at d
    have ne := real ok.1.1.1.1
    have top := named (decl order d rfl rfl active) (by simp [tag,d]) names
      (here.get 1 rfl) rfl ne.1 ne.2.1
    have n := quiet (here.get 1 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
    have v := quiet (here.get 2 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
    have l := quiet (here.get 3 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
    have r := quiet (here.get 4 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
    change Segment _ (i+5) _ at rest
    rw [show (a::as).length*5+2 = 5+(as.length*5+2) by simp; omega,
        ThorFamilyRegistry.split,ih ok.2 rest]
    simp only [scan,List.range'_succ,List.range'_zero,List.flatMap_cons,top,n,v,l,r,Nat.add_assoc]
    rfl

theorem ending {lib f b i} (order : ThorFrontRoles.Ordered (wire lib f))
    (active : opensAt (wire lib f) 0)
    (site : Segment (wire lib f) i (ThorFamilyRows.entry b i)) :
    scan (wire lib f) (links (input lib f)) i 6 = [⟨0,i,i+1,"main"⟩] := by
  have d := site.get 0 rfl
  simp only [Nat.add_zero] at d
  have first := adjacent order (site.get 1 rfl) rfl
  simp only [ThorFamilyRows.ident] at first
  have names : ids (links (input lib f)) i = [i+1] := by
    rw [ids,link (p:=input lib f) (w:=wire lib f) rfl d (by simp)]
    simp only [resolveEdges,List.map_cons,List.filterMap_cons,first]
    rfl
  have top := named (decl order d rfl rfl active) (by simp [tag,d]) names
      (site.get 1 rfl) rfl rfl (by exact of_decide_eq_true rfl)
  have n := quiet (site.get 1 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
  have v := quiet (site.get 2 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
  have l := quiet (site.get 3 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
  have r := quiet (site.get 4 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
  have z := quiet (site.get 5 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
  simp only [scan,List.range'_succ,List.range'_zero,List.flatMap_cons,top,n,v,l,r,z,Nat.add_assoc]
  rfl

end ThorFamilyLocals
