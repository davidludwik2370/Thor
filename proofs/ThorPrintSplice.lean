import ThorPrintOrigins

/- Retention through a whole batch of rewrites, including insertions
   immediately on either side. An element may carry its source location,
   so this works for both the file and its byte-by-byte diagnostic map. -/
namespace ThorPrintSplice
open ThorPrintCuts (Edit sorted cut cells)
open ThorPrintPlan (run past hit consumed interior)
variable {A : Type}

abbrev Patch (A : Type) := Nat × Nat × List A

def plan (xs : List (Patch A)) : List Edit :=
  xs.map fun (a,b,ys) => (a,b,ys.length)

def applyEdits (source : List A) (c : Nat) : List (Patch A) → List A
  | [] => source.drop c
  | (a,b,ys)::xs =>
    (source.drop c).take (a-c) ++ ys ++ applyEdits source b xs

theorem limit {c last xs} (h : sorted c last xs) : c ≤ last := by
  induction xs generalizing c with
  | nil => exact h
  | cons edit xs ih =>
    obtain ⟨a,b,k⟩ := edit
    obtain ⟨ca,ab,rest⟩ := h
    exact Nat.le_trans ca (Nat.le_trans ab (ih rest))

theorem count {source : List A} {c xs} (h : sorted c source.length (plan xs)) :
    (applyEdits source c xs).length = (cells c source.length (plan xs)).length := by
  have copied (a n) : (ThorPrintCuts.copy a n).length = n := by
    induction n generalizing a <;> simp_all [ThorPrintCuts.copy]
  induction xs generalizing c with
  | nil => simp [applyEdits,plan,cells,copied]
  | cons edit xs ih =>
    obtain ⟨a,b,ys⟩ := edit
    obtain ⟨ca,ab,rest⟩ := h
    have total := limit rest
    have later := ih rest
    simp only [applyEdits,List.length_append,List.length_take,List.length_drop,later,
      show plan ((a,b,ys)::xs) = (a,b,ys.length)::plan xs from rfl,cells,copied,List.length_replicate]
    omega

theorem before {p q a b c k} (xs) (pq : p < q) (next : q ≤ a) (ab : a ≤ b) :
    cut c 0 p true ((a,b,k)::xs) = p-c ∧ cut c 0 q false ((a,b,k)::xs) = q-c := by
  have skip (pos : Nat) (r : Bool) (le : pos ≤ a) (opening : r = true → pos < a) :
      cut c 0 pos r ((a,b,k)::xs) = pos-c := by
    have no : run past a b pos r = false := by
      apply Bool.eq_false_iff.mpr
      simp only [ne_eq,consumed]
      cases r <;> simp_all <;> omega
    have miss : run hit a b pos r = false := by
      apply Bool.eq_false_iff.mpr
      simp only [ne_eq,interior no]
      omega
    simp [cut,no,miss]
  exact ⟨skip p true (by omega) (by omega),skip q false next (by simp)⟩

theorem after {p q a b c k last xs} (pq : p < q) (prior : b ≤ p)
    (rest : sorted b last xs) (endPos : q ≤ last) :
    cut c 0 p true ((a,b,k)::xs) = (a-c+k) + cut b 0 p true xs ∧
    cut c 0 q false ((a,b,k)::xs) = (a-c+k) + cut b 0 q false xs := by
  have shift (pos : Nat) (r : Bool) (le : b ≤ pos) (hi : pos ≤ last)
      (done : run past a b pos r = true) :
      cut c 0 pos r ((a,b,k)::xs) = (a-c+k) + cut b 0 pos r xs := by
    rw [cut]
    simp only [done,↓reduceIte,ThorPrintCuts.corresponds r _ rest le hi,Nat.zero_add]
  exact ⟨shift p true prior (by omega) ((consumed ..).mpr (by simp; omega)),
    shift q false (by omega) endPos ((consumed ..).mpr (by omega))⟩

theorem retain {source : List A} {xs : List (Patch A)} {c p q}
    (ord : sorted c source.length (plan xs)) (cp : c ≤ p) (pq : p < q) (valid : q ≤ source.length)
    (apart : ∀ e ∈ xs, e.2.1 ≤ p ∨ q ≤ e.1) :
    let l := cut c 0 p true (plan xs)
    let r := cut c 0 q false (plan xs)
    r = l+(q-p) ∧ ((applyEdits source c xs).drop l).take (q-p) = (source.drop p).take (q-p) := by
  induction xs generalizing c with
  | nil =>
    simp only [plan,List.map_nil,cut,Nat.zero_add,applyEdits,List.drop_drop,Nat.add_sub_of_le cp]
    exact ⟨by omega,trivial⟩
  | cons edit xs ih =>
    obtain ⟨a,b,ys⟩ := edit
    obtain ⟨ca,ab,rest⟩ := ord
    have bound := limit rest
    have len : ((source.drop c).take (a-c)).length = a-c := by simp; omega
    simp only [show plan ((a,b,ys)::xs) = (a,b,ys.length)::plan xs from rfl,applyEdits]
    change sorted b source.length (plan xs) at rest
    have disjoint : b ≤ p ∨ q ≤ a := apart (a,b,ys) List.mem_cons_self
    rcases disjoint with bp|qa
    · obtain ⟨left,right⟩ := after (c := c) (a := a) (k := ys.length) pq bp rest valid
      rw [left,right]
      obtain ⟨w,e⟩ := ih rest bp (fun z h => apart z (List.mem_cons_of_mem _ h))
      refine ⟨by omega,?_⟩
      have size : a-c+ys.length = ((source.drop c).take (a-c) ++ ys).length := by rw [List.length_append,len]
      rw [size,← List.drop_drop,List.drop_left,e]
    · obtain ⟨left,right⟩ := before (c := c) (k := ys.length) (plan xs) pq qa ab
      rw [left,right]
      refine ⟨by omega,?_⟩
      rw [List.append_assoc,List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop,len]; omega),List.drop_take,
        List.drop_drop,Nat.add_sub_of_le cp,List.take_take,Nat.min_eq_left (by omega)]

end ThorPrintSplice
