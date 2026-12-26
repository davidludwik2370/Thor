import P3ConstantOutput

namespace Production.Standard.Constants
open PartC
set_option autoImplicit false

theorem product (s r : Text) (n : Int) :
    times s n = some r ↔ ThorValues.allowed true limit s.bytes.length n = true ∧
      r.nominal = s.nominal ∧ r.bytes = (List.replicate n.toNat s.bytes).flatten := by
  rw [ThorValues.size_guard]
  cases s with | mk bs ty =>
    cases r with | mk out id =>
      by_cases ok : ThorValues.allowed false limit bs.length n = true
      · cases bs with
        | nil =>
          have empty (k : Nat) : (List.replicate k ([] : List Nat)).flatten = [] := by
            induction k <;> simp_all [List.replicate_succ]
          simp [times,repeatable,guard,empty] <;> grind
        | cons b more => simp [times,repeatable,guard] <;> grind
      · simp [times,repeatable,ok,guard]; intro h; cases h

theorem measured {s r : Text} {n : Int} (h : times s n = some r) :
    0 ≤ n ∧ r.bytes.length = s.bytes.length * n.toNat ∧ r.bytes.length ≤ limit := by
  obtain ⟨valid,_,out⟩ := (product s r n).mp h
  rw [ThorValues.size_guard,ThorValues.allowed] at valid
  have len (k : Nat) :
      (List.replicate k s.bytes).flatten.length = s.bytes.length*k := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ,ih,Nat.mul_succ,Nat.add_comm]
  rw [out,len]
  simpa using valid

theorem cells_exact (xs : List Cell) : unpack (cells xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [cells,unpack,cells] at ih ⊢; exact ih

-- At every cut, the original cell identities survive, including the
-- originating site and contents of any borrowed nested slice.
theorem cut {p : Site} {a b r : Sequence} (h : concat p a b = some r) :
    r.content.take a.content.length = a.content ∧ r.content.drop a.content.length = b.content ∧
    r.content.length = a.content.length + b.content.length ∧
    outer p a.outer b.outer = some r.outer ∧ element a b = some r.elem ∧
    r.flexible = false := by
  unfold concat at h
  cases shape : outer p a.outer b.outer <;> cases ty : element a b <;>
    simp [shape,ty] at h
  subst r
  simp

theorem join_typed {p : Site} {a b r : Sequence} (h : concat p a b = some r)
    (left : a.content.all (holds a.elem)) (right : b.content.all (holds b.elem)) :
    r.elem ≠ .unknown ∧ r.content.all (holds r.elem) = true := by
  obtain ⟨lo,hi,_,_,el,_⟩ := cut h
  have transfer {xs : Sequence} {k : Kind} (ok : xs.content.all (holds xs.elem))
      (suit : xs.suitable k) : xs.content.all (holds k) := by
    simp only [Sequence.suitable,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at suit
    rcases suit with rfl|⟨_,ok⟩ <;> exact ok
  generalize key : r.elem = k at *
  unfold element at el
  generalize (if a.elem == Kind.unknown || (a.flexible && !b.flexible)
    then b.elem else a.elem) = chosen at el
  by_cases valid : (chosen != Kind.unknown && a.suitable chosen && b.suitable chosen) = true
  · simp [valid,guard] at el
    subst chosen
    simp only [Bool.and_eq_true,bne_iff_ne] at valid
    refine ⟨valid.1.1,?_⟩
    rw [← List.take_append_drop a.content.length r.content,lo,hi,List.all_append,
      transfer left valid.1.2,transfer right valid.2]
    rfl
  · simp [valid,guard] at el
    cases el

theorem ordered {p : Site} {a r : Sequence} {xs : List Sequence}
    (got : xs.foldlM (concat p) a = some r) :
    r.content = a.content ++ xs.flatMap Sequence.content := by
  induction xs generalizing a with
  | nil =>
    change some a = some r at got
    cases got
    simp
  | cons b bs ih =>
    rw [List.foldlM_cons] at got
    obtain ⟨next,step,rest⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨left,right,_⟩ := cut step
    have complete := List.take_append_drop a.content.length next.content
    rw [left,right] at complete
    rw [ih rest,← complete,List.flatMap_cons,List.append_assoc]

theorem all_contents {p : Site} {xs : List Sequence} {r : Sequence}
    (got : chain p xs = some r) : r.content = xs.flatMap Sequence.content := by
  unfold chain at got
  obtain ⟨seed,_,steps⟩ := Option.bind_eq_some_iff.mp got
  exact ordered steps

theorem preserves_views {p q l r : Site} {x y : Option String} {z : Option String}
    (h : outer p (.slice x l) (.slice y r) = some (.slice z q)) :
    x = y ∧ q = p := by
  simp [outer] at h
  grind

end Production.Standard.Constants
