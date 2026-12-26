import ThorFamilyUses

/- The semantic arithmetic reader must recover every operand and the
   final implicit return. No preselected target is an input to chain. -/
namespace ThorFamilyChain
open ThorFamilyRegistry
open ThorFamilyRead
open ThorFamilyReader (file)
open ThorFamilyUses (localSlot)
open ThorFamilyLocals (locals)
open ThorFamilyRoles (Segment)
open ThorFamilyLookup (table)
open ThorFamilyLex (next)
open ThorSemanticSites (kind name op site group scopedOwner locked target)
open ThorSemanticArithmetic (Line useOf chain)
open ThorFamilyRows (binding body)
open ThorScalar (Step admissible well)
open ThorFrontResolve (links ids edge interval)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def line (i : Nat) : Line := ⟨i,i+1,i+2,i+3,i+4⟩
def lines (i : Nat) (xs : List Step) := (List.range' i xs.length 5).map line
def statements (i : Nat) (xs : List Step) := List.range' i (xs.length+1) 5
def last (i : Nat) (xs : List Step) := i + xs.length*5

theorem lockedAt {lib f p i x a}
    (ok : admissible lib f) (seg : Segment (wire lib f) i (binding p x a i (o lib+9)))
    (mark : (p+4,next p x a-1) ∈ (file lib f).d.immutables) :
    locked (file lib f) i := by
  have slot := seg.get 1 rfl
  have h : ids (file lib f).l i = [i+1] := by
    change ids (links (input lib f)) _ = _
    rw [ids,(ThorFamilyLocals.line (ordered ok) seg).1]; rfl
  rw [locked,h,List.head?_cons,Option.any_some]
  apply List.any_eq_true.mpr
  refine ⟨_,mark,?_⟩
  rw [site,wireEq,interval,slot]
  exact beq_self_eq_true _

theorem bindingAt {lib f x p a i b}
    (ok : admissible lib f) (seg : Segment (wire lib f) i (binding p x a i (o lib+9)))
    (valid : ThorScalar.name a.localName) (supported : ThorScalar.supported a.op)
    (mark : (p+4,next p x a-1) ∈ (file lib f).d.immutables)
    (prev : Prev lib f x i p b) :
    ThorSemanticArithmetic.binding (file lib f) (b.decl,b.nameId) i = some (line i) := by
  have lockedEq := lockedAt ok seg mark
  have use := ThorFamilyUses.rhs ok seg prev
  have d := seg.get 0 rfl
  simp only [Nat.add_zero] at d
  have ⟨dec,bin⟩ := ThorFamilyLocals.line (ordered ok) seg
  have byId : (file lib f).l = links (input lib f) := rfl
  have good : name (file lib f) (i+1) ≠ "_" := by
    rw [name,wireEq,seg.get 1 rfl]
    exact (real valid).2.1
  have clean : scopedOwner (file lib f) (i+1) = false := rfl
  have oper : ["+", "-", "*"].contains (op (file lib f) (i+2)) = true := by
    rw [op,wireEq,seg.get 2 rfl]
    change ["+", "-", "*"].contains (ThorFrontParse.txt
      ⟨[a.op.toNat],p+4+a.localName.length+4+a.literal.length+1⟩) = true
    simp [ThorScalar.supported] at supported
    rcases supported with (h|h)|h <;> rw [h] <;> rfl
  have lit : op (file lib f) (i+3) = "integer" := by rw [op,wireEq,seg.get 3 rfl]; rfl
  have slot : ids (file lib f).l i = [i+1] := by rw [byId,ids,dec]; rfl
  have ty : edge (file lib f).l i "type" = none := by rw [byId,edge,dec]; rfl
  have attrs : group (file lib f) i "attributes" = some [] := by rw [group,byId,dec]; rfl
  have vals : group (file lib f) i "values" = some [i+2] := by rw [group,byId,dec]; rfl
  have left : edge (file lib f).l (i+2) "left" = some (i+3) := by rw [byId,edge,bin]; rfl
  have right : edge (file lib f).l (i+2) "right" = some (i+4) := by rw [byId,edge,bin]; rfl
  simp only [ThorSemanticArithmetic.binding,lockedEq,use,clean,oper,lit,bne_iff_ne.mpr good,
    slot,ty,attrs,vals,left,right,Option.bind_eq_bind,Option.bind_some,
    kindEq,ThorFrontFrames.tag,d,seg.get 1 rfl,seg.get 2 rfl,seg.get 3 rfl]
  rfl

def named (lib f i xs) := ∀ b ∈ locals (o lib+9) i xs,
  target (file lib f) b.nameId = some (b.decl,b.nameId)

theorem recover {lib f i p x b xs used} (ok : admissible lib f) (good : well used xs)
    (seg : Segment (wire lib f) i (body p x xs i (o lib+9)))
    (prev : Prev lib f x i p b) (bound : o lib+10 ≤ i)
    (registered : ∀ k ∈ locals (o lib+9) i xs, k ∈ table (input lib f))
    (marks : ∀ m ∈ ThorFamilyDetails.spans p x xs, m ∈ (file lib f).d.immutables) :
    chain (file lib f) (b.decl,b.nameId) (statements i xs) = some (lines i xs,last i xs) ∧
    named lib f i xs := by
  induction xs generalizing used i b x p with
  | nil =>
    have use := ThorFamilyUses.result ok seg prev
    have ret : kind (file lib f) i = "Return" := by
      have d := seg.get 0 rfl
      simp only [Nat.add_zero] at d
      rw [kindEq,ThorFrontFrames.tag,d]; rfl
    have value : group (file lib f) i "values" = some [i+1] := by
      change ((links (input lib f))[i]?.bind _) = _
      rw [ThorFamilyLocals.last (ordered ok) seg]; rfl
    refine ⟨?_,by simp [named,locals]⟩
    change chain _ _ [i] = _
    simp only [chain,ret,value,Option.bind_eq_bind,Option.bind_some,use]
    rfl
  | cons a as ih =>
    simp only [well,Bool.and_eq_true_iff] at good
    rw [body] at seg
    obtain ⟨here,rest⟩ := seg.split
    change Segment _ (i+5) _ at rest
    have mem : localSlot lib i a ∈ table (input lib f) :=
      registered _ List.mem_cons_self
    have row := bindingAt ok here good.1.1.1.1 good.1.2 (marks _ List.mem_cons_self) prev
    have advance := ThorFamilyUses.advance ok here bound good.1.1.1.1 mem
    have ⟨tail,ns⟩ := ih good.2 rest advance (by omega)
      (fun k m => registered k (List.mem_cons_of_mem _ m))
      (fun m h => marks m (List.mem_cons_of_mem _ h))
    refine ⟨?_,?_⟩
    · change chain _ (i,i+1) (statements (i+5) as) = _ at tail
      have step : statements i (a::as) = i::statements (i+5) as := List.range'_succ
      have more : statements (i+5) as = (i+5)::List.range' (i+5+5) as.length 5 := List.range'_succ
      have endEq : last i (a::as) = last (i+5) as := by simp [last]; omega
      rw [step,more,chain,row,endEq]
      change (do let (ls,z) ← chain (file lib f) (i,i+1) (statements (i+5) as)
                 pure (line i::ls,z)) = _
      rw [tail]
      simp only [lines,List.length_cons,List.range'_succ,List.map_cons]
      rfl
    · intro k m
      rcases List.mem_cons.mp m with rfl|m
      · exact ThorFamilyUses.self ok here good.1.1.1.1 mem
      · exact ns k m

end ThorFamilyChain
