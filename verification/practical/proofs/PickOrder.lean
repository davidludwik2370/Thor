import P3GeneralSpecApplications

namespace Practical.Pick
open Production.Standard.General Spec Source.Sequence.Fold Application
set_option autoImplicit false
variable {a : Selection.Input} {h : Callable.Header} {xs ys : List Callable.Header}

theorem nodup (full : Selection.complete a xs) : xs.Nodup := by
  apply (List.pairwise_map.mp full.2.1).imp
  rintro x y diff rfl
  exact diff ⟨rfl,.refl _⟩

theorem live (full : Selection.complete a xs) :
    h ∈ xs ↔ ∃ m ∈ Selection.alternatives a.target, ∃ p,
      Selection.applicable a m p ∧ p.header = h ∧ Selection.condition a p = some true := by
  refine ⟨full.2.2.2 h,?_⟩
  rintro ⟨m,seen,p,ok,rfl,yes⟩
  obtain ⟨b,got,iff⟩ := full.2.2.1 m seen p ok
  exact iff.mp (Option.some.inj (got.symm.trans yes))

theorem baseline {ns ms : List Nat} (perm : ns.Perm ms) (n : Nat) :
    ns.foldl max n = ms.foldl max n := by
  induction perm generalizing n with
  | nil => rfl
  | cons x _ ih => exact ih _
  | swap x y xs =>
    simp only [List.foldl_cons]
    congr 1
    omega
  | trans _ _ ih jk => exact (ih n).trans (jk n)

-- Extract exactly the ranking data. This also makes the step testable
-- independently of the type encoding carried by a complete frontend.
def winners (features : PartC.Callee → Nat) (score : Nat → PartC.Callee → Int)
    (live : List Callable.Header) :=
  let top := (live.map fun h => features h.key).foldl max 0
  live.filter fun h => live.all fun other => score top other.key ≤ score top h.key

theorem reorder (features score) (perm : xs.Perm ys) :
    (winners features score xs).Perm (winners features score ys) := by
  have top := baseline (perm.map fun h => features h.key) 0
  unfold winners
  simp only [top]
  apply (perm.filter _).trans
  apply List.Perm.of_eq
  congr 1
  funext h
  exact perm.all_eq

theorem independent (a : Selection.Input) (perm : xs.Perm ys) :
    (Selection.best a xs).Perm (Selection.best a ys) :=
  reorder (fun k => (a.group.native k).features) (Ranking.score a.group) perm

theorem same (one : Selection.complete a xs) (two : Selection.complete a ys) :
    (Selection.best a xs).Perm (Selection.best a ys) :=
  independent a ((List.perm_ext_iff_of_nodup (nodup one) (nodup two)).mpr
    fun _ => (live one).trans (live two).symm)

theorem unique (selected : Selection.selects a h) (full : Selection.complete a xs) :
    Selection.best a xs = [h] := by
  obtain ⟨_,other,pick⟩ := selected
  exact List.perm_singleton.mp (pick ▸ same full other)

theorem priority (selected : Selection.selects a h) (full : Selection.complete a xs) :
    let top := (xs.map fun d => (a.group.native d.key).features).foldl max 0
    let points := fun d : Callable.Header => Ranking.score a.group top d.key
    (∃ m ∈ Selection.alternatives a.target, ∃ p, Selection.applicable a m p ∧
      p.header = h ∧ Selection.condition a p = some true) ∧
    ∀ d ∈ xs, points d ≤ points h ∧ (points h = points d → h = d) := by
  have one := unique selected full
  have got : h ∈ Selection.best a xs := by simp [one]
  simp only [Selection.best,List.mem_filter,List.all_eq_true,decide_eq_true_eq] at got
  refine ⟨(live full).mp got.1,?_⟩
  intro d seen
  refine ⟨got.2 d seen,?_⟩
  intro eq
  have mem : d ∈ Selection.best a xs := by
    simp only [Selection.best,List.mem_filter,List.all_eq_true,decide_eq_true_eq]
    exact ⟨seen,fun o found => Int.le_trans (got.2 o found) (Int.le_of_eq eq)⟩
  rw [one] at mem
  exact (List.mem_singleton.mp mem).symm

end Practical.Pick
