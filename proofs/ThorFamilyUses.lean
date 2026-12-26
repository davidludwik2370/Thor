import ThorFamilyRead

namespace ThorFamilyUses
open ThorFamilyRegistry
open ThorFamilyReader (file)
open ThorFamilyLocals (locals)
open ThorFamilyRead
open ThorFamilyScope (passive)
open ThorFrontFrames (tag)
open ThorFrontResolve (Binding interval links ids edge)
open ThorFamilyLookup (answer table)
open ThorFamilyRoles (Segment)
open ThorFamilyLex (next enc)
open ThorScalar (File Bytes Step admissible)
open ThorSemanticSites (kind target bytesAt group)
open ThorSemanticArithmetic (useOf)
open ThorFamilyRows (binding body)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def localSlot (lib : Bool) (i : Nat) (a : Step) : Binding :=
  ⟨o lib+9,i,i+1,label a.localName⟩

theorem advance {lib f p x a i} (ok : admissible lib f)
    (site : Segment (wire lib f) i (binding p x a i (o lib+9)))
    (active : o lib+10 ≤ i) (valid : ThorScalar.name a.localName)
    (mem : localSlot lib i a ∈ table (input lib f)) :
    Prev lib f a.localName (i+5) (next p x a) (localSlot lib i a) := by
  have d := site.get 0 rfl
  simp only [Nat.add_zero] at d
  refine ⟨valid,mem,rfl,bytes ok valid (site.get 1 rfl),by simp [localSlot,frames],by simp [localSlot],
    ?_,?_,Or.inr ⟨?_,?_⟩⟩
  · change o lib < i; omega
  · change i ≠ o lib+9; omega
  · simp [tag,localSlot,d]
  · simp [interval,localSlot,d,ThorFrontParse.finish,ThorFamilyWords.token,
      ThorFamilyLex.length,next]

theorem rhs {lib f p x a i b} (ok : admissible lib f)
    (site : Segment (wire lib f) i (binding p x a i (o lib+9)))
    (prev : Prev lib f x i p b) :
    useOf (file lib f) (i+4) (b.decl,b.nameId) := by
  have d := site.get 0 rfl
  simp only [Nat.add_zero] at d
  have v := site.get 2 rfl
  have rhs := site.get 4 rfl
  have order := ordered ok
  have decl := passive order d rfl (ThorFamilySignature.paths ok).1 (by intros; rfl)
  have bin := passive order v rfl decl (by intros; rfl)
  have path := passive order rhs rfl bin (by intros; rfl)
  apply reads ok prev rhs path
  · intro k m
    rcases List.mem_cons.mp m with rfl|m
    · simp [tag,v]
    rcases List.mem_cons.mp m with rfl|m
    · simp [tag,d]
    exact cleanTail k m
  · have h := prev.earlier
    simp only [List.mem_cons,not_or]
    exact ⟨by omega,by omega,by simpa using outside prev⟩
  · omega

theorem result {lib f p x i b} (ok : admissible lib f)
    (site : Segment (wire lib f) i (body p x [] i (o lib+9)))
    (prev : Prev lib f x i p b) :
    useOf (file lib f) (i+1) (b.decl,b.nameId) := by
  have d := site.get 0 rfl
  simp only [Nat.add_zero] at d
  have rhs := site.get 1 rfl
  have order := ordered ok
  have ret := passive order d rfl (ThorFamilySignature.paths ok).1 (by intros; rfl)
  have path := passive order rhs rfl ret (by intros; rfl)
  apply reads ok prev rhs path
  · intro k m
    rcases List.mem_cons.mp m with rfl|m
    · simp [tag,d]
    exact cleanTail k m
  · intro m
    exact (outside prev) ((List.mem_cons.mp m).resolve_left (Nat.ne_of_lt prev.earlier))
  · omega

theorem self {lib f p x a i} (ok : admissible lib f)
    (site : Segment (wire lib f) i (binding p x a i (o lib+9)))
    (valid : ThorScalar.name a.localName)
    (mem : localSlot lib i a ∈ table (input lib f)) :
    target (file lib f) (i+1) = some (i,i+1) := by
  have d := site.get 0 rfl
  simp only [Nat.add_zero] at d
  have n := site.get 1 rfl
  have order := ordered ok
  have decl := passive order d rfl (ThorFamilySignature.paths ok).1 (by intros; rfl)
  have path := passive order n rfl decl (by intros; rfl)
  have bound := (List.getElem?_eq_some_iff.mp n).choose
  have id : i+1 ∈ ids (links (input lib f)) i := by
    rw [ids,(ThorFamilyLocals.line order site).1]; exact List.mem_cons_self
  refine ThorFamilyLookup.selected (p:=input lib f) order n rfl (lengthOf valid i _) path
    (ThorFamilyUnique.names ok).1 mem rfl List.mem_cons_self ?_
  apply ThorFamilyLookup.visible _ (path.parents _ bound) (Or.inl ?_) _
    (Or.inr id) (Or.inr (Or.inr (Or.inr id)))
  · simp [localSlot,tag,d]
  · intro k m
    left
    rcases List.mem_cons.mp m with rfl|m
    · simp [tag,d]
    exact cleanTail k m

end ThorFamilyUses
