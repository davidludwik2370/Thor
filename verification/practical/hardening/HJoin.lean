import OwnEffects

namespace Practical.Hardening.Join
open Practical.Own
set_option autoImplicit false

-- Recompute at the point of use, after resolving each branch's current
-- binding. Never turn a read certificate into a cleanup permission.
def merge (issue : Owner → Bool) : List Path → Facts
  | [] => snapshot ⟨fun _ => .absent, none, false⟩
  | p :: ps => widen issue (snapshot p) (merge issue ps)

def formed (p : Path) := ∀ o, p.chosen = some o → p.life o ≠ .absent

theorem includes {p : Path} {ps : List Path} (issue : Owner → Bool)
    (present : formed p) (member : p ∈ ps) : Covers (merge issue ps) p := by
  induction ps with
  | nil => contradiction
  | cons a ps ih =>
    apply widen_covers
    rcases List.mem_cons.mp member with rfl | h
    · exact Or.inl (exact_path present)
    · exact Or.inr (ih h)

theorem admitted {ps : List Path} {p : Path} {o : Owner} {issue}
    (present : formed p) (member : p ∈ ps) (selected : p.chosen = some o)
    (accepted : (merge issue ps).permits o) : p.life o = .live :=
  permits_live (includes issue present member) selected accepted

-- A fresh merge uses exact snapshots, with no prior version stamps.
def full : Owner → Bool := fun _ => true

theorem direct (ps : List Path) :
    (merge full ps).unknown = false ∧ ∀ o, (merge full ps).version o = 0 := by
  induction ps with
  | nil => simp [merge,snapshot]
  | cons a ps ih => simp [merge,widen,snapshot,ih.1,ih.2]

theorem precise (ps : List Path) (o : Owner)
    (valid : ∀ p ∈ ps, p.chosen = some o → p.life o = .live) :
    (merge full ps).permits o ∧
      ((merge full ps).refs o → (merge full ps).life o .live) := by
  induction ps with
  | nil => simp [merge,snapshot,Facts.permits]
  | cons p ps ih =>
    obtain ⟨prev,live⟩ := ih (fun a h => valid a (List.mem_cons_of_mem _ h))
    have now := valid p List.mem_cons_self
    have one : (snapshot p).permits o := by
      by_cases eq : p.chosen = some o
      · simp [Facts.permits,snapshot,eq,now eq]
      · simp [Facts.permits,snapshot,eq]
    have anyLive : (merge full (p::ps)).refs o → (merge full (p::ps)).life o .live := by
      intro ref
      apply Bool.or_eq_true_iff.mpr
      rcases Bool.or_eq_true_iff.mp ref with x|x
      · exact Or.inl (beq_iff_eq.mpr (now (beq_iff_eq.mp x)))
      · exact Or.inr (live x)
    refine ⟨?_,anyLive⟩
    by_cases ref : (merge full (p::ps)).refs o
    · by_cases dead : (merge full (p::ps)).life o .dead
      · have stamped : (merge full (p::ps)).stamped o := by
          change ((snapshot p).refs o || (merge full ps).refs o) = true at ref
          change ((snapshot p).life o .dead || (merge full ps).life o .dead) = true at dead
          simp only [Facts.stamped,merge,widen,ref,dead,one,prev,(direct ps).1,(direct ps).2]
          simp [full,snapshot,limit]
        simp [Facts.permits,stamped]
      · simp [Facts.permits,anyLive ref,dead]
    · simp [Facts.permits,ref]

theorem exactRead (ps : List Path) (o : Owner) (wf : ∀ p ∈ ps, formed p) :
    (merge full ps).permits o ↔ ∀ p ∈ ps, p.chosen = some o → p.life o = .live :=
  ⟨fun ok p mem choice => admitted (wf p mem) mem choice ok, fun ok => (precise ps o ok).1⟩

end Practical.Hardening.Join
