import P3GeneralPublication

namespace Production.Standard.General.Staging.Publication.Tests
open PartC Standard.Graph Safety
set_option autoImplicit false

def payloadBits : Value := ⟨"bytes",[97],[]⟩
def first : Ref := ⟨1,17,0⟩
def second : Ref := ⟨1,18,0⟩
def root (b : Ref) : Value := ⟨"two", List.replicate 16 0,[(0,first),(8,b)]⟩
def image : Image := ⟨root second,[(first,payloadBits),(second,payloadBits)]⟩
def host : Heap := ⟨{Literal.initial with
  objects := image.cells, owners := [(first,1),(second,2)]},19⟩
def left : Ref := ⟨2,1,0⟩
def right : Ref := ⟨2,2,0⟩
def copies : Moved := [(first,left),(second,right)]
def empty : Heap := ⟨Literal.initial,1⟩
def result : Heap := ⟨{Literal.initial with
    objects := [(left,payloadBits),(right,payloadBits)], owners := [(left,9),(right,9)]},3⟩
def restored := rewriteValue copies image.value

theorem paths {p a} (edge : At host [image.value] p a) :
    (p = [0,0] ∧ a = first) ∨ (p = [0,1] ∧ a = second) := by
  induction edge with
  | @root i x j off r get ref =>
    cases i with
    | succ => simp at get
    | zero =>
      cases Option.some.inj get
      cases j with
      | zero => exact .inl ⟨rfl,(congrArg Prod.snd (Option.some.inj ref)).symm⟩
      | succ j =>
        cases j with
        | zero => exact .inr ⟨rfl,(congrArg Prod.snd (Option.some.inj ref)).symm⟩
        | succ => simp [image,root] at ref
  | child prev read edge ih =>
    rcases ih with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      change some payloadBits = some _ at read <;>
      cases read <;> simp [payloadBits] at edge

theorem distinct : Production.origin first ≠ Production.origin second := by decide

theorem captured : Captured host image := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e mem
    simp only [image,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> rfl
  · intro a mem
    simp only [keys,image,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨[0,0],.root rfl rfl⟩
    · exact ⟨[0,1],.root rfl rfl⟩
  · intro p a edge
    rcases paths edge with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
  · intro p q a b l r alias
    rcases paths l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases paths r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> try rfl
    · exact (distinct alias).elim
    · exact (distinct alias.symm).elim

theorem restoredTree : Materialized host empty result image copies restored := by
  refine ⟨captured,⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,by decide,?_,rfl,?_,?_,?_⟩,?_⟩
  · simp [keys,image,first,second,Production.origin]
  · simp [image,children,Authority.handles,payloadBits]
  · simp [copies,keys,image]
  · simp [copies,empty,result,left,right]
  · simp [copies,left,right]
  · simp [image,root,keys,first,second,Production.origin]
  · intro e mem
    change e ∈ [(left,payloadBits),(right,payloadBits)] at mem
    simp at mem
    rcases mem with rfl | rfl <;> rfl
  · intro e mem
    simp [copies] at mem
    rcases mem with rfl | rfl <;> exact ⟨9,rfl⟩
  · intro a old
    have l : (a == left) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      contradiction
    have r : (a == right) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      contradiction
    simp [result,empty,Literal.initial,List.lookup,l,r]
  · exact ⟨by simp [Fresh,empty,Literal.initial],
      by simp [Fresh,result,left,right],rfl,fun _ => 9,rfl⟩

theorem independentOwners :
    ¬sameAllocation left right ∧
    ∃ w : Window, w.base = right ∧ w.owns result.shared ∧ empty.next ≤ right.generation :=
  ⟨fun eq => (by decide : left.generation ≠ right.generation) eq.2,Publication.owner restoredTree (p := [0,1]) (.root rfl rfl)⟩

theorem aliasRejected {h cells} : ¬Captured h ⟨root first,cells⟩ := by
  intro copy
  have no := copy.tree [0,0] [0,1] first first (.root rfl rfl) (.root rfl rfl) rfl
  contradiction

theorem orphanRejected {h} :
    ¬Captured h ⟨payloadBits,[(first,payloadBits)]⟩ := by
  intro copy
  obtain ⟨p,mem⟩ := copy.used first (by simp [keys])
  have impossible : ∀ q a, At h [payloadBits] q a → False := by
    intro q a edge
    induction edge with
    | root get ref =>
      have eq := List.mem_of_getElem? get
      simp at eq
      subst_vars
      simp [payloadBits] at ref
    | child _ _ _ ih => exact ih
  exact impossible _ _ mem

end Production.Standard.General.Staging.Publication.Tests
