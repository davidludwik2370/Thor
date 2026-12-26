import ThorFamilyDispatch

/- Inductive frame property of the shared byte splicer. After each edit the
   unconsumed source starts at a different offset from the output. -/
namespace ThorFamilyApply
open ThorInput (Edit word applyEdits)
open ThorScalar ThorFamilyLex ThorFamilyPlan ThorFamilyDispatch
open ThorSharedRender (View assemble expected)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem splice (pre old post dst : List Nat) (off : Nat) (out es)
    (tail : applyEdits post (off+pre.length+old.length) es = some out) :
    applyEdits (pre ++ (old ++ post)) off
      (⟨off+pre.length,off+pre.length+old.length,dst⟩::es) =
      some (pre ++ dst ++ out) := by
  have room : off + pre.length + old.length ≤ pre.length + old.length + post.length + off := by omega
  rw [applyEdits,show off+pre.length+old.length-off = pre.length+old.length by omega,
    Nat.add_sub_cancel_left,List.take_left,← List.append_assoc,← List.length_append,
    List.drop_left]
  simp only [List.length_append,tail,guard,decide_eq_true room,decide_eq_true (Nat.le_add_right _ _),
    Bool.true_and,↓reduceIte,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

def before (a : Step) := ascii "    " ++ a.localName ++ ascii " :"
def after (a : Step) (x : Bytes) := [32] ++ a.literal ++ [32,a.op,32] ++ x ++ [10]

theorem bodyEdits (lib : Bool) (xs : List Step) (x : Bytes) (pre : Bytes) (off : Nat) :
    applyEdits (enc (pre ++ rows .thor lib x xs)) off
      (changes (shape (off+pre.length) x xs)) =
      some (enc (pre ++ rows .odin lib x xs)) := by
  induction xs generalizing x pre off with
  | nil =>
    have e := splice (enc (pre ++ ascii "    ")) [] (enc (x ++ suffixText lib))
      (word "return ") off _ [] rfl
    rw [length,List.length_append] at e
    simp only [changes,shape,List.map_nil,List.nil_append,rows,joined,List.append_assoc] at e ⊢
    exact e
  | cons a as ih =>
    let start := off+(pre ++ before a).length
    have loc : start = off+pre.length+4+a.localName.length+2 := by
      simp only [start,before,List.length_append,show (ascii "    ").length = 4 by rfl,
        show (ascii " :").length = 2 by rfl,Nat.add_assoc]
    have resume : start+1+(after a x).length = next (off+pre.length) x a := by
      simp only [loc,after,next,List.length_append,List.length_cons,List.length_nil]
      omega
    have h := ih a.localName (after a x) (start+1)
    rw [resume] at h
    have e := splice (enc (pre ++ before a)) [62] (enc (after a x ++ rows .thor lib a.localName as))
      [61] off _ _ (by rw [length]; exact h)
    have z : off+(enc (pre ++ before a)).length = off+pre.length+4+a.localName.length+2 :=
      (congrArg (off+·) (length _)).trans loc
    rw [z] at e
    simp only [changes,shape,List.map_cons,List.cons_append,changeAt] at e ⊢
    simp only [before,after,rows,joined,List.append_assoc] at e ⊢
    exact e

def lead (lib : Bool) (f : File) :=
  ascii "package " ++ f.pkg ++ afterPackage lib ++ f.symbol ++ ascii " :: "
def tail (f : File) := ascii "(" ++ f.param ++ ascii ": int) -> int {\n"
def top (lib : Bool) (f : File) := lead lib f ++ (ascii "fn" ++ tail f)

theorem cuts (lib f) :
    text .thor lib f = top lib f ++ rows .thor lib f.param f.steps ∧
    (lead lib f).length = (derived lib f).start ∧
    (top lib f).length = pivot lib f := by
  refine ⟨?_,?_,?_⟩
  · simp only [top,lead,tail,text,List.append_assoc]
    rfl
  · simp only [derived,lead,symbolAt,List.length_append]
    rfl
  · simp only [top,lead,tail,pivot,symbolAt,List.length_append]
    simp only [show (ascii " :: ").length = 4 by rfl,show (ascii "fn").length = 2 by rfl,
      show (ascii "(").length = 1 by rfl,show (ascii "package ").length = 8 by rfl,
      show (ascii ": int) -> int {\n").length = 16 by rfl]
    omega

theorem header (lib f) :
    applyEdits (enc (top lib f)) 0
      [⟨(derived lib f).start,(derived lib f).start+2,word "proc"⟩] =
      some (enc (ThorSharedOutput.header lib f)) := by
  have h := splice (enc (lead lib f)) (enc (ascii "fn")) (enc (tail f))
    (word "proc") 0 _ [] rfl
  rw [length,Nat.zero_add,(cuts lib f).2.1] at h
  simp only [top,ThorSharedOutput.header,lead,tail,joined,List.append_assoc] at h ⊢
  exact h

def sourceView (lib : Bool) (f : File) : View :=
  let v := derived lib f
  ⟨enc (text .thor lib f),v.start,v.splitAt,changes v.chain,v.param,v.qual,v.owner,
    v.owner+5,v.owner+5+3⟩

theorem rendered (lib f) : assemble (sourceView lib f) = some (expected lib f) := by
  obtain ⟨file,_,splitAt⟩ := cuts lib f
  have h := bodyEdits lib f.steps f.param [] (pivot lib f)
  simp only [List.nil_append,List.length_nil,Nat.add_zero] at h
  have len : (enc (top lib f)).length = (derived lib f).splitAt :=
    (length _).trans splitAt
  have a : ThorSharedRender.decode (enc (ThorSharedOutput.header lib f)) =
      ThorSharedOutput.header lib f := decode _
  have b : ThorSharedRender.decode (enc (rows .odin lib f.param f.steps)) =
      rows .odin lib f.param f.steps := decode _
  simp only [assemble,sourceView,file,joined,← len,List.take_left,List.drop_left,header,
    Option.bind_eq_bind,Option.bind_some]
  rw [len]
  simp only [derived,h,Option.bind_some,Option.pure_def,a,b]
  cases lib <;> rfl

theorem selected {lib f} (ok : admissible lib f) :
    view (enc (text .thor lib f)) (derived lib f) = some (sourceView lib f) := by
  have valid := (Bool.and_eq_true_iff.mp ok).2
  have h := ordered _ (ops valid (pivot lib f) f.param)
  simp only [view,derived,h,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl
end ThorFamilyApply
