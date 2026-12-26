import ThorFamilyChildren

/- Supply the plan selected by the semantic reader, with no binding
   hypothesis. Keep the predicate on the bytes independent of the plan. -/
namespace ThorFamilySelection
open ThorFamilyRegistry
open ThorFamilyLex (pivot enc)
open ThorFamilyRead
open ThorFamilyReader (file)
open ThorFamilyChain (lines last statements)
open ThorSemanticSites (kind bytesAt group name children)
open ThorFrontResolve (edge ids links interval)
open ThorSemanticArithmetic (Plan plan chain)
open ThorScalar (File admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def expected (lib : Bool) (f : File) : Plan :=
  let i := o lib
  ⟨i,i+4,i+5,i+8,i+9,lines (i+10) f.steps,last (i+10) f.steps⟩

theorem sequence {lib f} (ok : admissible lib f) :
    let i := o lib
    chain (file lib f) (i+3,i+4) (statements (i+10) f.steps) =
      some ((expected lib f).rows,(expected lib f).last) ∧
    ThorFamilyChain.named lib f (i+10) f.steps := by
  apply ThorFamilyChain.recover ok (Bool.and_eq_true_iff.mp ok).2
    (segments lib f).2.1 (start ok) (Nat.le_refl _)
  · intro k m
    rw [ThorFamilyBindings.registered ok]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ m))
  · exact fun _ m => m

theorem keyword (lib f) : (bytesAt (file lib f) (o lib)).take 2 = [102,110] := by
  have h := (ThorFamilySignature.segment lib f).get 0 rfl
  simp only [Nat.add_zero] at h
  have gap : 2 ≤ ThorFamilyBody.close (pivot lib f) f.param f.steps+1 -
      (ThorFamilyLex.symbolAt lib f+f.symbol.length+4) := by
    have lt := ThorFamilyValid.distance (pivot lib f) f.param f.steps
    unfold pivot at lt ⊢
    omega
  rw [bytesAt,ThorSemanticSites.site,intervalEq,interval,h]
  change (((enc (ThorScalar.text .thor lib f)).drop (ThorFamilyPlan.derived lib f).start).take
    (ThorFamilyBody.close (pivot lib f) f.param f.steps+1 -
      (ThorFamilyLex.symbolAt lib f+f.symbol.length+4))).take 2 = _
  obtain ⟨src,len,_⟩ := ThorFamilyApply.cuts lib f
  rw [List.take_take,Nat.min_eq_left gap,src,ThorFamilyApply.top,List.append_assoc,
    ThorFamilyLex.joined,← len,← ThorFamilyLex.length (ThorFamilyApply.lead lib f),List.drop_left,
    ThorFamilyLex.joined,ThorFamilyLex.joined]
  rfl

theorem selected {lib f} (ok : admissible lib f) :
    plan (file lib f) (o lib) = some (expected lib f) := by
  let i := o lib
  have s := ThorFamilySignature.segment lib f
  have h := s.get 0 rfl
  simp only [Nat.add_zero] at h
  have proc : kind (file lib f) i = "Procedure" := by rw [kindEq,ThorFrontFrames.tag,h]; rfl
  have body : kind (file lib f) (i+9) = "Block" := by rw [kindEq,ThorFrontFrames.tag,s.get 9 rfl]; rfl
  have ⟨p,t,n,r⟩ := ThorFamilySignature.roleLinks ok
  have l : (file lib f).l = links (input lib f) := rfl
  have sig : edge (file lib f).l i "type" = some (i+1) := by rw [edge,l,p]; rfl
  have args : edge (file lib f).l (i+1) "params" = some (i+2) := by rw [edge,l,t]; rfl
  have slot : ids (file lib f).l (i+3) = [i+4] := by rw [ids,l,n]; rfl
  have ty : edge (file lib f).l (i+3) "type" = some (i+5) := by rw [edge,l,n]; rfl
  have res : edge (file lib f).l (i+1) "results" = some (i+6) := by rw [edge,l,t]; rfl
  have out : edge (file lib f).l (i+7) "type" = some (i+8) := by rw [edge,l,r]; rfl
  have blk : edge (file lib f).l i "body" = some (i+9) := by rw [edge,l,p]; rfl
  have ht := ok
  simp only [admissible,Bool.and_eq_true_iff] at ht
  have valid : name (file lib f) (i+4) ≠ "_" := by
    rw [name,wireEq,s.get 4 rfl]; exact (real ht.1.1.1.2).2.1
  have ⟨_,a,b,c,d,e⟩ := ThorFamilyChildren.allSites lib f
  have ⟨x,y⟩ := ThorFamilyUnique.intTypes ok
  have run := (sequence ok).1
  subst i
  simp only [plan,proc,keyword,beq_self_eq_true,Bool.and_self,guard,ite_true,Option.pure_def,
    Option.bind_eq_bind,Option.bind_some,
    sig,args,a,slot,ty,b,x,bne_iff_ne.mpr valid,res,c,out,d,y,blk,body,e,run]
  rfl

theorem opened {lib f} (ok : admissible lib f) :
    ∃ actual, ThorSemanticSites.openFile "pilot.thor" (ThorFamilyParse.raw lib f) = some actual ∧
      plan actual (o lib) = some (expected lib f) ∧
      ThorFamilyChain.named lib f (o lib+10) f.steps := by
  refine ⟨file lib f,ThorFamilyReader.opened ok (by decide +kernel),selected ok,(sequence ok).2⟩

end ThorFamilySelection
