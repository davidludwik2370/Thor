import ThorFamilyShadow

/- Discharge the renderer’s remaining positions on the original source.
   A name link by itself would not establish that the marker, operation
   and final return position are the ones the dispatcher will edit. -/
namespace ThorFamilySites
open ThorFamilyRegistry
open ThorFamilyReader (file)
open ThorFamilyPlan (shape derived)
open ThorFamilyApply (before after)
open ThorFamilyRoles (Segment)
open ThorFamilyRows (body binding)
open ThorFamilyLex (enc next pivot)
open ThorFamilyRead (kindEq wireEq)
open ThorFamilyChain (statements last)
open ThorFamilyPacket (line positions block)
open ThorSemanticSites (site kind op group)
open ThorFrontResolve (interval ids links)
open ThorScalar (Step Bytes well admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

theorem correctLine {lib f p x a i}
    (ok : admissible lib f) (seg : Segment (wire lib f) i (binding p x a i (o lib+9)))
    (supported : ThorScalar.supported a.op)
    (byte : (file lib f).bytes[p+4+a.localName.length+2]? = some 62) :
    line (file lib f) i ⟨p+4+a.localName.length+2,a.op⟩ := by
  have d := seg.get 0 rfl
  simp only [Nat.add_zero] at d
  have v := seg.get 2 rfl
  have dec := (ThorFamilyLocals.line (ordered ok) seg).1
  have byId : (file lib f).l = links (input lib f) := rfl
  have slot : ids (file lib f).l i = [i+1] := by rw [byId,ids,dec]; rfl
  have vals : group (file lib f) i "values" = some [i+2] := by rw [group,byId,dec]; rfl
  have loc : (site (file lib f) (i+1)).last = p+4+a.localName.length := by
    rw [site,wireEq,interval,seg.get 1 rfl]
    simp [ThorFamilyRows.ident,ThorFamilyWords.token,ThorFrontParse.extent,
      ThorFrontParse.finish,ThorFamilyLex.length]
  have oper : op (file lib f) (i+2) = String.singleton (Char.ofNat a.op.toNat) := by
    rw [op,wireEq,v]
    simp [ThorScalar.supported] at supported
    rcases supported with (h|h)|h <;> rw [h] <;> rfl
  rw [line,slot,vals]
  have blank : op (file lib f) i = "" := by rw [op,wireEq,d]; rfl
  simp only [oper,blank,kindEq,ThorFrontFrames.tag,d,v,byte,loc,supported,wireEq,
    decide_eq_true (List.getElem?_eq_some_iff.mp d).choose,
    decide_eq_true (List.getElem?_eq_some_iff.mp v).choose,beq_self_eq_true]
  rfl

theorem allLines {lib f xs used x p i pre} (ok : admissible lib f) (good : well used xs)
    (seg : Segment (wire lib f) i (body p x xs i (o lib+9)))
    (pos : (pre : Bytes).length = p)
    (src : (file lib f).bytes = enc (pre ++ ThorScalar.rows .thor lib x xs))
    (plan : ThorSemanticArithmetic.Plan) (endId : plan.last = last i xs) :
    positions (file lib f) plan (shape p x xs).last (shape p x xs).lines (statements i xs) := by
  induction xs generalizing used p x i pre with
  | nil =>
    have h := seg.get 0 rfl
    simp only [Nat.add_zero] at h
    have final : plan.last = i := by simpa [last] using endId
    change positions _ _ (p+4) [] [i] = true
    rw [positions,final]
    simp only [kindEq,site,op,wireEq,ThorFrontFrames.tag,interval,h,
      decide_eq_true (List.getElem?_eq_some_iff.mp h).choose,beq_self_eq_true]
    exact (beq_self_eq_true (p+4))
  | cons a as ih =>
    simp only [well,Bool.and_eq_true_iff] at good
    rw [body] at seg
    obtain ⟨here,rest⟩ := seg.split
    let more := pre ++ before a
    have loc : more.length = p+4+a.localName.length+2 := by
      simp only [more,before,List.length_append,pos,Nat.add_assoc]
      rfl
    have split : (file lib f).bytes =
        enc (more ++ ([62] ++ (after a x ++ ThorScalar.rows .thor lib a.localName as))) := by
      simp only [src,ThorScalar.rows,more,before,after,List.append_assoc]; rfl
    have byte : (file lib f).bytes[p+4+a.localName.length+2]? = some 62 := by
      rw [split,← loc,ThorFamilyLex.joined,← ThorFamilyLex.length more,
        List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
    have tail := ih good.2 (i:=i+5) rest (pre:=more ++ [62] ++ after a x) (by
        simp only [List.length_append,loc,after,List.length_cons,List.length_nil]
        unfold next; omega) (by rw [split]; simp only [List.append_assoc])
      (by rw [endId]; simp [last]; omega)
    have step : statements i (a::as) = i::statements (i+5) as := List.range'_succ
    rw [step,shape]
    simp only [positions,correctLine ok here good.1.2 byte,Bool.true_and,tail]

theorem aligned {lib f} (ok : admissible lib f) :
    block (file lib f) (ThorFamilySelection.expected lib f) (derived lib f).chain := by
  have b := (ThorFamilySignature.segment lib f).get 9 rfl
  have h := allLines ok (Bool.and_eq_true_iff.mp ok).2 (segments lib f).2.1
    (ThorFamilyApply.cuts lib f).2.2 (congrArg enc (ThorFamilyApply.cuts lib f).1)
    (ThorFamilySelection.expected lib f) rfl
  rw [block,show (ThorFamilySelection.expected lib f).body = o lib+9 from rfl,
    (ThorFamilyChildren.allSites lib f).2.2.2.2.2]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,h⟩
  simp only [kindEq,op,wireEq,ThorFrontFrames.tag,b,
    decide_eq_true (List.getElem?_eq_some_iff.mp b).choose]
  rfl

end ThorFamilySites
