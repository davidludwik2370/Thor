import ThorFamilyLocals

/- Both forms have the same ten-row procedure signature and body root.
   In particular the result fields, field and int all share a span. -/
namespace ThorFamilySignature
open ThorIndexFrontend (Wire resolveEdges)
open ThorFrontFrames
open ThorFrontResolve (Binding links ids edge)
open ThorFamilyRoles
open ThorFamilyRegistry
open ThorFamilyLex (symbolAt pivot)
open ThorFamilyRows (ident header)
open ThorFamilyBody (close)
open ThorFamilyWords (token)
open ThorFrontGrammar (tok)
open ThorFrontParse (extent finish)
open ThorScalar (File admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def core (lib : Bool) (f : File) : Wire :=
  let z := symbolAt lib f
  let endPos := close (pivot lib f) f.param f.steps+1
  let k := z+f.symbol.length+4
  let x := token f.param (k+3)
  let r := k+3+f.param.length
  let t := tok "int" (r+2)
  let u := tok "int" (r+10)
  let owner := o lib
  let sig := (k,r+13)
  let block := (r+14,endPos)
  let args := (k+3,r+5)
  let param := (k+3,finish t)
  let result := extent u
  [
   ⟨"Procedure",(k,endPos),some 1,"","",0,⟨[("body",block),("type",sig)],[("where",[])]⟩⟩,
   ⟨"ProcedureType",sig,some owner,"","",0,⟨[("params",args),("results",result)],[]⟩⟩,
   ⟨"Fields",args,some (owner+1),"","",0,⟨[],[]⟩⟩,
   ⟨"Field",param,some (owner+2),"","",0,⟨[("type",extent t)],[("names",[extent x])]⟩⟩,
   ident x (owner+3),ident t (owner+3),
   ⟨"Fields",result,some (owner+1),"","",0,⟨[],[]⟩⟩,
   ⟨"Field",result,some (owner+6),"","",0,⟨[("type",result)],[("names",[])]⟩⟩,
   ident u (owner+7),
   ⟨"Block",block,some owner,"","",0,⟨[],[]⟩⟩]

theorem segment (lib f) : Segment (wire lib f) (o lib) (core lib f) := by
  have h := (segments lib f).1
  have eq : header lib f = (header lib f).take (o lib) ++ core lib f := by cases lib <;> rfl
  rw [eq] at h
  have k := h.split.2
  have len : ((header lib f).take (o lib)).length = o lib := by cases lib <;> rfl
  rwa [len,Nat.zero_add] at k

theorem roleLinks {lib f} (ok : admissible lib f) :
    let i := o lib
    let l := links (input lib f)
    l[i]? = some ⟨[("body",i+9),("type",i+1)],[("where",[])]⟩ ∧
    l[i+1]? = some ⟨[("params",i+2),("results",i+6)],[]⟩ ∧
    l[i+3]? = some ⟨[("type",i+5)],[("names",[i+4])]⟩ ∧
    l[i+7]? = some ⟨[("type",i+8)],[("names",[])]⟩ := by
  have order := ordered ok
  have site := segment lib f
  have h0 := site.get 0 rfl
  have h1 := site.get 1 rfl
  have h2 := site.get 2 rfl
  have h3 := site.get 3 rfl
  have h4 := site.get 4 rfl
  have h5 := site.get 5 rfl
  have h6 := site.get 6 rfl
  have h7 := site.get 7 rfl
  have h8 := site.get 8 rfl
  have h9 := site.get 9 rfl
  simp only [Nat.add_zero] at h0
  have procType := adjacent order h1 rfl
  have params := adjacent (o:=o lib+1) order h2 rfl
  have param := adjacent (o:=o lib+3) order h4 rfl
  have ty := second (o:=o lib+3) order h4 h5 rfl (by simp [ident,extent,token,tok]; omega)
  have result := adjacent (o:=o lib+7) order h8 rfl
  have block := child (o:=o lib) order h9 rfl (by
    intro j lo hi y hy
    have choices : j = o lib+1 ∨ j = o lib+2 ∨ j = o lib+3 ∨ j = o lib+4 ∨ j = o lib+5 ∨ j = o lib+6 ∨ j = o lib+7 ∨ j = o lib+8 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h1] at hy; cases hy; intro bad; have e := congrArg Prod.fst bad; dsimp only at e; omega
    · rw [h2] at hy; cases hy; intro bad; have e := congrArg Prod.fst bad; dsimp only at e; omega
    · rw [h3] at hy; cases hy; intro bad; have e := congrArg Prod.fst bad; dsimp only at e; omega
    · rw [h4] at hy; cases hy; intro bad; have e := congrArg Prod.fst bad; dsimp only [ident,extent,token] at e; omega
    · rw [h5] at hy; cases hy; intro bad; have e := congrArg Prod.fst bad; dsimp only [ident,extent,tok] at e; omega
    · rw [h6] at hy; cases hy; intro bad; have e := congrArg Prod.fst bad; dsimp only [extent,tok] at e; omega
    · rw [h7] at hy; cases hy; intro bad; have e := congrArg Prod.fst bad; dsimp only [extent,tok] at e; omega
    · rw [h8] at hy; cases hy; intro bad; have e := congrArg Prod.fst bad; dsimp only [ident,extent,tok] at e; omega)
  have results := child (o:=o lib+1) order h6 rfl (by
    intro j lo hi y hy
    have choices : j = o lib+2 ∨ j = o lib+3 ∨ j = o lib+4 ∨ j = o lib+5 := by omega
    rcases choices with rfl|rfl|rfl|rfl
    · rw [h2] at hy; cases hy; intro bad; have e := congrArg Prod.fst bad; dsimp only [extent,tok] at e; omega
    · rw [h3] at hy; cases hy; intro bad; have e := congrArg Prod.fst bad; dsimp only [extent,tok] at e; omega
    · rw [h4] at hy; cases hy; intro bad; have e := congrArg Prod.fst bad; dsimp only [ident,extent,token,tok] at e; omega
    · rw [h5] at hy; cases hy; intro bad; have e := congrArg Prod.fst bad; dsimp only [ident,extent,tok] at e; omega)
  simp only [ident] at param ty result
  refine ⟨?_,?_,?_,?_⟩
  · refine (link (w:=wire lib f) (p:=input lib f) rfl h0 (by simp)).trans ?_
    simp only [resolveEdges,List.map_cons,List.filterMap_cons,procType,block]
    rfl
  · refine (link (w:=wire lib f) (p:=input lib f) rfl h1 (by simp)).trans ?_
    simp only [resolveEdges,List.filterMap_cons,params,results]
    rfl
  · refine (link (w:=wire lib f) (p:=input lib f) rfl h3 (by simp)).trans ?_
    simp only [resolveEdges,List.map_cons,List.filterMap_cons,param,ty]
    rfl
  · refine (link (w:=wire lib f) (p:=input lib f) rfl h7 (by simp)).trans ?_
    simp only [resolveEdges,List.map_cons,List.filterMap_cons,result]
    rfl


def param (lib : Bool) (f : File) : Binding :=
  ⟨o lib,o lib+3,o lib+4,label f.param⟩

theorem procOpen (lib f) : opensAt (wire lib f) (o lib) := by
  have h := (segment lib f).get 0 rfl
  simp only [Nat.add_zero] at h
  unfold opensAt
  rw [show tag (wire lib f) (o lib) = "Procedure" by simp [tag,h]]
  rfl

theorem blockOpen (lib f) : opensAt (wire lib f) (o lib+9) := by
  have s := segment lib f
  have h := s.get 0 rfl
  have b := s.get 9 rfl
  simp only [Nat.add_zero] at h
  simp only [opensAt,upId,tag,b,h,Option.bind_some,Option.map_some,Option.getD_some]
  rfl

theorem paths {lib f} (ok : admissible lib f) :
    let w := wire lib f
    let i := o lib
    ThorFamilyScope.Path w (i+9) [i,1,0] [i+9,i,0] ∧
    ThorFamilyScope.Path w (i+3) [i+2,i+1,i,1,0] [i+1,i,0] := by
  have order := ordered ok
  have s := segment lib f
  have z := (segments lib f).1
  have root := ThorFamilyScope.root (z.get 0 rfl) rfl
  have d := ThorFamilyScope.passive order (z.get 1 rfl) rfl root (by intros; rfl)
  have p := ThorFamilyScope.opened order (s.get 0 rfl) rfl d (procOpen lib f)
  have b := ThorFamilyScope.opened order (s.get 9 rfl) rfl p (blockOpen lib f)
  have t := ThorFamilyScope.opened order (s.get 1 rfl) rfl p (by
    unfold opensAt
    rw [show tag (wire lib f) (o lib+1) = "ProcedureType" by simp [tag,s.get 1 rfl]]
    rfl)
  have args := ThorFamilyScope.passive order (s.get 2 rfl) rfl t (by intros; rfl)
  exact ⟨b,ThorFamilyScope.passive order (s.get 3 rfl) rfl args (by intros; rfl)⟩

theorem owner {lib f} (ok : admissible lib f) :
    let w := wire lib f
    ThorFrontResolve.owner w (build w w.length) (links (input lib f)) (o lib+3) = some (o lib) := by
  have s := segment lib f
  have a := s.get 0 rfl
  simp only [Nat.add_zero] at a
  have bound := (List.getElem?_eq_some_iff.mp (s.get 3 rfl)).choose
  have path := (paths ok).2.parents _ bound
  have proto : ThorFrontResolve.prototype (wire lib f) (o lib+3) true = some (o lib+1) := by
    simp only [ThorFrontResolve.prototype,path,List.find?_cons,tag,s.get 2 rfl,s.get 1 rfl,Option.map_some,Option.getD_some]
    rfl
  have fieldTag : tag (wire lib f) (o lib+3) = "Field" := by simp [tag,s.get 3 rfl]
  have sigTag : tag (wire lib f) (o lib+1) = "ProcedureType" := by simp [tag,s.get 1 rfl]
  have home : ThorFrontResolve.home (wire lib f) (o lib+1) = o lib := by
    simp [ThorFrontResolve.home,tag,upId,s.get 1 rfl,a]
  simp [ThorFrontResolve.owner,fieldTag,proto,sigTag,home]

theorem registered {lib f} (ok : admissible lib f) :
    scan (wire lib f) (links (input lib f)) (o lib) 10 = [param lib f] := by
  have s := segment lib f
  have n := (roleLinks ok).2.2
  have idsIn : ids (links (input lib f)) (o lib+3) = [o lib+4] := by rw [ids,n.1]; rfl
  have idsOut : ids (links (input lib f)) (o lib+7) = [] := by rw [ids,n.2]; rfl
  have out : reg (wire lib f) (links (input lib f)) (o lib+7) = [] := by
    have k : tag (wire lib f) (o lib+7) = "Field" := by simp [tag,s.get 7 rfl]
    unfold reg
    split <;> simp [k,idsOut]
  have h := ok
  simp only [admissible,Bool.and_eq_true_iff] at h
  have ne := real h.1.1.1.2
  have regIn := named (owner ok) (by simp [tag,s.get 3 rfl]) idsIn (s.get 4 rfl) rfl ne.1 ne.2.1
  have q0 := quiet (s.get 0 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
  have q1 := quiet (s.get 1 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
  have q2 := quiet (s.get 2 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
  have q4 := quiet (s.get 4 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
  have q5 := quiet (s.get 5 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
  have q6 := quiet (s.get 6 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
  have q8 := quiet (s.get 8 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
  have q9 := quiet (s.get 9 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
  simp only [Nat.add_zero] at q0
  simp only [scan,List.range'_succ,List.range'_zero,List.flatMap_cons,Nat.add_assoc,
    q0,q1,q2,regIn,q4,q5,q6,out,q8,q9]
  rfl

end ThorFamilySignature
