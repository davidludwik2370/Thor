import ThorPrintPlan

/- The oracle expands the output into individual input intervals. Production
   only needs two neighboring edits, even for very long replacements. -/
namespace ThorPrintCuts
open ThorPrintPlan
abbrev Edit := Nat × Nat × Nat
abbrev Bytes := List (Nat × Nat)

def sorted (cursor last : Nat) : List Edit → Prop
  | [] => cursor ≤ last
  | (a,b,_)::xs => cursor ≤ a ∧ a ≤ b ∧ sorted b last xs

def copy (lo : Nat) : Nat → Bytes
  | 0 => []
  | n+1 => (lo,lo+1) :: copy (lo+1) n

def cells (cursor last : Nat) : List Edit → Bytes
  | [] => copy cursor (last-cursor)
  | (a,b,k)::xs => copy cursor (a-cursor) ++
      List.replicate k (a,b) ++ cells b last xs

def spent (p : Nat) (opening : Bool) (x : Nat × Nat) : Bool :=
  if opening then decide (x.2 ≤ p) else decide (x.1 < p)

def rank (p : Nat) (opening : Bool) (xs : Bytes) :=
  (xs.filter (spent p opening)).length

theorem sum (p opening l r) :
    rank p opening (l ++ r) = rank p opening l + rank p opening r := by
  simp [rank]

theorem retained (p opening lo n) :
    rank p opening (copy lo n) = min n (p-lo) := by
  induction n generalizing lo with
  | zero => simp [rank,copy]
  | succ n ih =>
    rw [copy]
    change rank p opening ([(lo,lo+1)] ++ _) = _
    rw [sum,ih]
    by_cases h : lo < p
    · have ok : spent p opening (lo,lo+1) = true := by cases opening <;> simp [spent] <;> omega
      simp [rank,ok]; omega
    · have ok : spent p opening (lo,lo+1) = false := by cases opening <;> simp [spent] <;> omega
      simp [rank,ok]; omega

theorem replacement (p opening a b k) :
    rank p opening (List.replicate k (a,b)) =
      if spent p opening (a,b) then k else 0 := by
  induction k with
  | zero => simp [rank]
  | succ n ih =>
    rw [List.replicate_succ]
    change rank p opening ([(a,b)] ++ _) = _
    rw [sum,ih]
    by_cases e : spent p opening (a,b) = true <;> simp [rank,e,Nat.add_comm]

theorem following {c last xs p} (opening) (ord : sorted c last xs) (lt : p ≤ c ∧ (p = c → opening = false)) :
    rank p opening (cells c last xs) = 0 := by
  induction xs generalizing c with
  | nil => simp [cells,retained,Nat.sub_eq_zero_of_le lt.1]
  | cons edit xs ih =>
    obtain ⟨a,b,k⟩ := edit
    obtain ⟨ca,ab,rest⟩ := ord
    have lt' : p ≤ b ∧ (p = b → opening = false) := by cases opening <;> simp_all <;> omega
    have skip : spent p opening (a,b) = false := by cases opening <;> simp_all [spent] <;> omega
    rw [cells,sum,sum,retained,replacement,ih rest lt']
    simp [skip,Nat.sub_eq_zero_of_le lt.1]

-- Search for the partition point. 'out' is the end of the previous
-- replacement. The first non-consumed edit is the only possible hit.
def cut (cursor out p : Nat) (opening : Bool) : List Edit → Nat
  | [] => out + (p-cursor)
  | (a,b,k)::xs =>
    let start := out + (a-cursor)
    if run past a b p opening then cut b (start+k) p opening xs
    else if run hit a b p opening then (if opening then start else start+k)
    else out + (p-cursor)

theorem partitioned {c last a b k xs p opening}
    (ord : sorted c last ((a,b,k)::xs)) (stop : run past a b p opening = false) :
    ∀ e ∈ xs, run past e.1 e.2.1 p opening = false := by
  obtain ⟨_,ab,rest⟩ := ord
  have q := mt (consumed a b p opening).mpr (by simp [stop])
  have bound : p ≤ b ∧ (p = b → opening = false) := by
    cases opening <;> simp_all <;> omega
  clear ab stop q
  induction xs generalizing b with
  | nil => simp
  | cons edit tail ih =>
    obtain ⟨x,y,z⟩ := edit
    obtain ⟨bx,xy,rest⟩ := rest
    have bound' : p ≤ y ∧ (p = y → opening = false) := by
      cases opening <;> simp_all <;> omega
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · apply Bool.eq_false_iff.mpr
      simp only [ne_eq,consumed]
      cases opening <;> simp_all <;> omega
    · exact ih rest bound' e he

theorem corresponds {c last xs p} (opening out) (ord : sorted c last xs)
    (lo : c ≤ p) (hi : p ≤ last) :
    cut c out p opening xs = out + rank p opening (cells c last xs) := by
  induction xs generalizing c out with
  | nil => rw [cut,cells,retained]; omega
  | cons edit xs ih =>
    obtain ⟨a,b,k⟩ := edit
    obtain ⟨ca,ab,rest⟩ := ord
    rw [cut,cells,sum,sum,retained,replacement]
    simp only
    by_cases h : run past a b p opening = true
    · have q := (consumed a b p opening).mp h
      rw [ite_eq_left h,ih _ rest (by omega)]
      cases opening <;> simp [spent] <;> split <;> simp_all <;> omega
    · rw [ite_eq_right h]
      have stop := Bool.eq_false_iff.mpr h
      have q := mt (consumed a b p opening).mpr h
      have bound : p ≤ b ∧ (p = b → opening = false) := by cases opening <;> simp_all <;> omega
      rw [following opening rest bound]
      simp only [interior stop]
      cases opening <;> simp_all [spent] <;> repeat' first | omega | split


theorem ordered {c last xs} (ord : sorted c last xs) :
    ∀ x ∈ cells c last xs, x.1 ≤ x.2 := by
  have aux (lo n : Nat) : ∀ x ∈ copy lo n, x.1 ≤ x.2 := by
    induction n generalizing lo with
    | zero => simp [copy]
    | succ n ih => simp [copy]; exact fun a b mem => ih _ (a,b) mem
  induction xs generalizing c with
  | nil => exact aux _ _
  | cons edit xs ih =>
    obtain ⟨a,b,k⟩ := edit
    obtain ⟨_,ab,rest⟩ := ord
    intro x mem
    rw [cells,List.mem_append,List.mem_append] at mem
    rcases mem with (h|h)|h
    · exact aux _ _ x h
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      exact ab
    · exact ih rest x h

def interval (xs : List Edit) (a b : Nat) :=
  (cut 0 0 a true xs,cut 0 0 b (a == b) xs)

theorem bounds {last xs a b} (ord : sorted 0 last xs) (ab : a ≤ b) (valid : b ≤ last) :
    (interval xs a b).1 ≤ (interval xs a b).2 ∧
    (interval xs a b).2 ≤ (cells 0 last xs).length := by
  simp only [interval,corresponds _ _ ord (Nat.zero_le a) (Nat.le_trans ab valid),
    corresponds _ _ ord (Nat.zero_le b) valid,Nat.zero_add,rank]
  refine ⟨?_,List.length_filter_le _ _⟩
  by_cases h : a = b
  · simp [h]
  have good := ordered ord
  generalize cells 0 last xs = rs at *
  induction rs with
  | nil => simp
  | cons x rs ih =>
    have ok := good x (by simp)
    have rest := ih (fun y mem => good y (List.mem_cons_of_mem _ mem))
    simp only [List.filter_cons]
    split <;> split <;> simp_all [spent] <;> omega

end ThorPrintCuts
