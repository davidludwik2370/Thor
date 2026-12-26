import ThorFamilyUnique
import ThorSemanticArithmetic

/- Invariant at the start of a statement. The argument or previous
   local is registered, in scope and finished before the current read.
   Keep source spelling, visibility and the two slot indices separate. -/
namespace ThorFamilyRead
open ThorFamilyRegistry
open ThorFamilyReader (file)
open ThorFamilyWords (token)
open ThorFamilyRows (ident)
open ThorFamilyLex (enc)
open ThorFamilyScope (Path)
open ThorFrontFrames (tag)
open ThorFrontResolve (Binding interval links ids)
open ThorFamilyLookup (answer table)
open ThorScalar (File Bytes admissible)
open ThorSemanticSites (kind target bytesAt)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem wireEq (lib f) : (file lib f).w = wire lib f := (ThorFamilyWire.resolved lib f).symm
theorem kindEq (lib f i) : kind (file lib f) i = tag (wire lib f) i := by
  rw [kind,wireEq]
theorem intervalEq (lib f i) : interval (file lib f).w i = interval (wire lib f) i := by
  rw [wireEq]
theorem lengthOf {x} (hx : ThorScalar.name x) (j p) :
    (ident (token x p) j).span.1 < (ident (token x p) j).span.2 := by
  simp [ident,token,ThorFrontParse.extent,ThorFrontParse.finish,ThorFamilyLex.length,width hx]

theorem bytes {lib f i x p j} (ok : admissible lib f) (hx : ThorScalar.name x)
    (row : (wire lib f)[i]? = some (ident (token x p) j)) :
    bytesAt (file lib f) i = enc x := by
  have good := ThorFamilyValid.valid ok
  rw [← ThorFamilyWire.resolved] at good
  have h := (ThorFrontResolve.validRow good row).1 rfl
  have ne : (ident (token x p) j).name ≠ "_" := (real hx).2.1
  have w := lengthOf hx j p
  have actual := h (by
    simp only [ThorFrontResolve.synthetic,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false,
      beq_eq_false_iff_ne.mpr (Nat.ne_of_lt w),Bool.false_and])
  rw [bytesAt,ThorSemanticSites.site,intervalEq,interval,row]
  exact actual.trans (ThorFamilyValid.letters hx p)

def frames (lib : Bool) := [o lib+9,o lib,0]

structure Prev (lib : Bool) (f : File) (x : Bytes) (i p : Nat) (b : Binding) : Prop where
  valid : ThorScalar.name x
  mem : b ∈ table (input lib f)
  text : label x = b.text
  bytes : bytesAt (file lib f) b.nameId = enc x
  frame : b.frame ∈ frames lib
  earlier : b.decl < i
  inside : o lib < b.decl
  nonblock : b.decl ≠ o lib+9
  origin : tag (wire lib f) b.decl = "Field" ∨
    (tag (wire lib f) b.decl = "Declaration" ∧ (interval (wire lib f) b.decl).2 ≤ p)

theorem start {lib f} (ok : admissible lib f) :
    Prev lib f f.param (o lib+10) (ThorFamilyLex.pivot lib f) (ThorFamilySignature.param lib f) := by
  have h := ok
  simp only [admissible,Bool.and_eq_true_iff] at h
  have s := ThorFamilySignature.segment lib f
  refine ⟨h.1.1.1.2,?_,rfl,bytes ok h.1.1.1.2 (s.get 4 rfl),?_,?_,?_,?_,Or.inl ?_⟩
  · rw [ThorFamilyBindings.registered ok]
    exact List.mem_cons_of_mem _ (List.mem_cons_self)
  · simp [frames,ThorFamilySignature.param]
  · simp [ThorFamilySignature.param]
  · simp [ThorFamilySignature.param]
  · simp [ThorFamilySignature.param]
  · simp [tag,ThorFamilySignature.param,s.get 3 rfl]

theorem reads {lib f x i p b u q j ps}
    (ok : admissible lib f) (prev : Prev lib f x i p b)
    (row : (wire lib f)[u]? = some (ident (token x q) j))
    (path : Path (wire lib f) u ps (frames lib))
    (clean : ∀ k ∈ ps, tag (wire lib f) k ≠ "Field")
    (outside : b.decl ∉ ps) (le : p ≤ q) :
    ThorSemanticArithmetic.useOf (file lib f) u (b.decl,b.nameId) := by
  have hi := (List.getElem?_eq_some_iff.mp row).choose
  have ht : target (file lib f) u = some (b.decl,b.nameId) := by
    refine ThorFamilyLookup.selected (p:=input lib f) (ordered ok) row rfl
      (lengthOf prev.valid j q) path (ThorFamilyUnique.names ok).1 prev.mem prev.text prev.frame ?_
    apply ThorFamilyLookup.visible _ (path.parents _ hi) _ (fun k m => Or.inl (clean k m))
      (Or.inl outside)
    · rcases prev.origin with h|⟨_,h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (by
          simp only [interval,row]
          exact Nat.le_trans h le)))
    · exact prev.origin.elim Or.inr (Or.inl ∘ And.left)
  simp [ThorSemanticArithmetic.useOf,kindEq,tag,row,ident,ht,bytes ok prev.valid row,prev.bytes]

theorem cleanTail {lib f} (j) (mem : j ∈ [o lib+9,o lib,1,0]) :
    tag (wire lib f) j ≠ "Field" := by
  have s := ThorFamilySignature.segment lib f
  have h0 := s.get 0 rfl
  have z := (segments lib f).1
  have d := z.get 1 rfl
  have r := z.get 0 rfl
  simp only [Nat.zero_add,Nat.add_zero] at h0 d r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> simp [tag,s.get 9 rfl,h0,d,r]

theorem outside {lib f x i p b} (prev : Prev lib f x i p b) :
    b.decl ∉ [o lib+9,o lib,1,0] := by
  have hi := prev.inside
  have no := prev.nonblock
  have pos : 1 < o lib := by cases lib <;> decide
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

end ThorFamilyRead
