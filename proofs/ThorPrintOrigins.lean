import ThorPrintCuts
import ThorTokens

/- Flatten arbitrary concatenations, wrapper annotations and repeated
   fragments. Exact chunks fetch bytes from the source image. A synthetic
   chunk points to its whole owning construct, independent of its size. -/
namespace ThorPrintOrigins
open ThorInput (Bytes)
abbrev Image := String → Bytes
abbrev Origin := String × Nat × Nat × Bool
abbrev Segment := Bytes × Origin
abbrev Mark := Nat × Nat × String × Origin

inductive Fragment where
  | copy (file : String) (first count : Nat)
  | generated (file : String) (first last : Nat) (value : Bytes)
  | concat (x y : Fragment)
  | wrap (kind : String) (site : Origin) (x : Fragment)

def text (image : Image) : Fragment → Bytes
  | .copy f a n => ((image f).drop a).take n
  | .generated _ _ _ bs => bs
  | .concat x y => text image x ++ text image y
  | .wrap _ _ x => text image x

def rows (image : Image) : Fragment → List Segment
  | .copy f a n =>
    let chunk := ((image f).drop a).take n
    [(chunk,f,a,a+chunk.length,true)]
  | .generated f a b bs => [(bs,f,a,b,false)]
  | .concat x y => rows image x ++ rows image y
  | .wrap _ _ x => rows image x

def marks (image : Image) (base : Nat) : Fragment → List Mark
  | .copy .. | .generated .. => []
  | .concat x y => marks image base x ++ marks image (base+(text image x).length) y
  | .wrap k o x => marks image base x ++ [(base,base+(text image x).length,k,o)]

theorem unchanged (img x) : (rows img x).flatMap Prod.fst = text img x := by
  induction x <;> simp_all [rows,text]

theorem annotated {img base x a b k o}
    (h : (a,b,k,o) ∈ marks img base x) :
    ∃ pre inner post, text img x = pre ++ inner ++ post ∧
      a = base + pre.length ∧ b = a + inner.length := by
  induction x generalizing base with
  | copy | generated => simp [marks] at h
  | concat x y hx hy =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨l,m,r,eq,ha,hb⟩ := hx h
      exact ⟨l,m,r ++ text img y,by simp [text,eq],ha,hb⟩
    · obtain ⟨l,m,r,eq,ha,hb⟩ := hy h
      exact ⟨text img x ++ l,m,r,by simp [text,eq],by simp [ha,Nat.add_assoc],hb⟩
  | wrap tag site y ih =>
    rcases List.mem_append.mp h with h|h
    · exact ih h
    · simp only [List.mem_singleton,Prod.mk.injEq] at h
      exact ⟨[],text img y,[],by simp [text],by simp [h.1],by simp [h.2.1,h.1]⟩

def locate (i : Nat) : List Segment → Option (Nat × Origin)
  | [] => none
  | (bs,f,a,b,exactCopy)::rest =>
    if i < bs.length then
      bs[i]?.map fun u => (u,f,if exactCopy then (a+i,a+i+1,true) else (a,b,false))
    else locate (i-bs.length) rest

theorem partition (i rs) :
    (locate i rs).map Prod.fst = (rs.flatMap Prod.fst)[i]? := by
  induction rs generalizing i with
  | nil => simp [locate]
  | cons row rs ih =>
    obtain ⟨bs,f,a,b,e⟩ := row
    simp only [locate,List.flatMap_cons]
    split
    · rename_i h
      rw [List.getElem?_append_left h]
      cases bs[i]? <;> rfl
    · rename_i h
      rw [List.getElem?_append_right (by omega),ih]

theorem soundRow {img x bs f a b} (row : (bs,f,a,b,true) ∈ rows img x) :
    bs = ((img f).drop a).take bs.length ∧ b = a+bs.length := by
  induction x with
  | copy =>
    simp [rows] at row
    obtain ⟨rfl,rfl,rfl,rfl⟩ := row
    simp
  | generated => simp [rows] at row
  | wrap _ _ _ ih => exact ih row
  | concat _ _ hx hy => exact (List.mem_append.mp row).elim hx hy

theorem copied {rs : List Segment} {i u f a b}
    (found : locate i rs = some (u,f,a,b,true)) :
    ∃ bs first last j, (bs,f,first,last,true) ∈ rs ∧ bs[j]? = some u ∧
      a = first + j ∧ b = a+1 := by
  induction rs generalizing i with
  | nil => contradiction
  | cons row rs ih =>
    obtain ⟨bs,file,l,r,e⟩ := row
    rw [locate] at found
    split at found
    · cases e <;> simp [Option.map_eq_some_iff] at found
      obtain ⟨_,pos,rfl,rfl,rfl,rfl⟩ := found
      exact ⟨bs,l,r,i,List.mem_cons_self,pos,rfl,rfl⟩
    · obtain ⟨s,t,v,j,h,hj,ha,hb⟩ := ih found
      exact ⟨s,t,v,j,List.mem_cons_of_mem _ h,hj,ha,hb⟩

theorem origin {img x i u f a b}
    (found : locate i (rows img x) = some (u,f,a,b,true)) :
    (text img x)[i]? = some u ∧ (img f)[a]? = some u ∧ b = a+1 := by
  have emitted := partition i (rows img x)
  rw [found,unchanged] at emitted
  obtain ⟨bs,l,r,j,h,hj,rfl,hb⟩ := copied found
  have copyEq := (soundRow h).1
  have bound := (List.getElem?_eq_some_iff.mp hj).choose
  rw [copyEq] at hj
  rw [List.getElem?_take_of_lt bound,List.getElem?_drop] at hj
  exact ⟨emitted.symm,hj,hb⟩

-- Exact neighbors can be coalesced in Rust. Compare the denotation at
-- every emitted byte, without requiring the same partition or empty rows.
def equivalent (left right : List Segment) :=
  left.flatMap Prod.fst == right.flatMap Prod.fst &&
  (List.range (left.flatMap Prod.fst).length).all (fun i => locate i left == locate i right)

theorem outside {rs : List Segment} {i} (h : (rs.flatMap Prod.fst).length ≤ i) :
    locate i rs = none := by
  have e := partition i rs
  rw [List.getElem?_eq_none h] at e
  simpa using e

theorem packed {left right} (ok : equivalent left right = true) :
    left.flatMap Prod.fst = right.flatMap Prod.fst ∧ ∀ i, locate i left = locate i right := by
  simp only [equivalent,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  refine ⟨ok.1,fun i => ?_⟩
  by_cases h : i < (left.flatMap Prod.fst).length
  · exact ok.2 i h
  · have hi := Nat.le_of_not_lt h
    rw [outside hi,outside (by rw [← ok.1]; exact hi)]

def files (ss : List Segment) (ms : List Mark) :=
  ss.map (fun s => s.2.1) ++ ms.map (fun m => m.2.2.2.1)

theorem coverage {ss ms f} :
    f ∈ files ss ms ↔
      (∃ s ∈ ss, s.2.1 = f) ∨ (∃ m ∈ ms, m.2.2.2.1 = f) := by
  simp [files]

end ThorPrintOrigins
