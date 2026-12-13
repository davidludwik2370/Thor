import VetFn

/- The floor is a completeness theorem against the *concrete* obligations,
   for normalized programs within a budget. Both branches and every contained
   subview must be valid. No claim is made about infeasible branch pruning. -/
namespace VetFn
open VetAccess VetStorage
variable {c : Caller} {h : Extent} {live : Owners} {next : Nat}

theorem selectable (c : Caller) (h : Extent) (p : Place) :
    ∃ v, Select c h p v := by
  induction p with
  | input i => exact ⟨c.arg i,rfl⟩
  | owned i => exact ⟨full h (c.high+i),rfl⟩
  | part p ih =>
    obtain ⟨v,sel⟩ := ih
    exact ⟨v,v,sel,rfl,Nat.le_refl _,Nat.le_refl _⟩

theorem required (t : Tracks c h live next) (w : Bool) (p : Place)
    (ok : ∀ v, Select c h p v →
      (c.high ≤ v.id → 0 < h v.id) ∧ (w = true → c.high ≤ v.id)) :
    available live w p = true := by
  induction p with
  | input x =>
    have lt := (c.valid x).1
    have a := (ok (c.arg x) rfl).2
    cases w <;> simp_all [available] <;> omega
  | owned i =>
    have a := (ok (full h (c.high+i)) rfl).1 (Nat.le_add_right ..)
    simpa [available] using (t.exactLive i).mp a
  | part p ih =>
    exact ih (fun v sel => ok v ⟨v,sel,rfl,Nat.le_refl _,Nat.le_refl _⟩)

theorem sole_place (t : Tracks c h live next) (p : Place)
    (ok : ∀ v, Select c h p v → c.high ≤ v.id ∧ Whole h v) :
    ∃ i, p = .owned i ∧ i ∈ live := by
  cases p with
  | input x => exact False.elim ((Nat.not_le_of_gt (c.valid x).1) (ok (c.arg x) rfl).1)
  | owned i => exact ⟨i,rfl,(t.exactLive i).mp (ok (full h (c.high+i)) rfl).2.1.1⟩
  | part p =>
    -- A strict projection has no whole-owner contract. The empty subview
    -- at the start is one of its possible realizations.
    obtain ⟨v,sel⟩ := selectable c h p
    have a := (ok ⟨v.id,v.start,0⟩ ⟨v,sel,rfl,Nat.le_refl _,by simp⟩).2
    simp [Whole, Live] at a
    omega

theorem no_owners (t : Tracks c h live next) (same : h = c.initial) : live = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i mem
  have pos := (t.exactLive i).mpr mem
  simp [same, c.fresh _ (Nat.le_add_right ..)] at pos

theorem unique_owner {i : Nat} (nd : live.Nodup) (present : i ∈ live)
    (only : live.filter (· != i) = []) : live = [i] := by
  cases live with
  | nil => simp at present
  | cons j rest =>
    simp only [List.filter_cons] at only
    by_cases same : j = i
    · subst j
      simp at only
      have absent := (List.nodup_cons.mp nd).1
      have empty : rest = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro k mem
        have := only k mem
        exact absent (by simpa [this] using mem)
      rw [empty]
    · simp [same] at only

theorem complete (b : Body) (t : Tracks c h live next) (nd : live.Nodup)
    (ok : Pre c h next b) : check live next b = true := by
  induction b generalizing h live next with
  | scalar => simp [check, no_owners t ok]
  | give p =>
    obtain ⟨i,rfl,mem⟩ := sole_place t p (fun v sel => ⟨(ok v sel).1, (ok v sel).2.1⟩)
    have same := (ok (full h (c.high+i)) rfl).2.2
    simp [check, unique_owner nd mem (no_owners (released t i) same)]
  | use p w b ih =>
    exact Bool.and_eq_true_iff.mpr ⟨required t w p (fun v sel =>
      ⟨(ok.1 v sel).2.1, (ok.1 v sel).2.2.1⟩), ih t nd ok.2⟩
  | alloc b ih =>
    have absent : next ∉ live := fun m => (Nat.lt_irrefl next) (t.bounded _ m)
    exact ih (allocated t (n:=1) (by decide)) (List.nodup_cons.mpr ⟨absent,nd⟩)
      (ok.2 1 (by decide))
  | free p b ih =>
    obtain ⟨i,rfl,mem⟩ := sole_place t p (fun v sel => ⟨(ok v sel).1, (ok v sel).2.1⟩)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr mem,
      ih (released t i) (nd.filter _) (ok (full h (c.high+i)) rfl).2.2⟩
  | branch a b ia ib => exact Bool.and_eq_true_iff.mpr ⟨ia t nd ok.1, ib t nd ok.2⟩

def cost : Body → Nat
  | .scalar | .give _ => 1
  | .use _ _ b | .alloc b | .free _ b => cost b + 1
  | .branch a b => cost a + cost b + 1

def admitBody (budget : Nat) (b : Body) := decide (cost b ≤ budget) && check [] 0 b

theorem floor (budget : Nat) (b : Body) :
    admitBody budget b = true ↔ cost b ≤ budget ∧ ∀ c : Caller, Pre c c.initial 0 b := by
  simp only [admitBody, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun h => ⟨h.1, safe_for_all_callers b h.2⟩, fun h => ⟨h.1,?_⟩⟩
  let c : Caller := ⟨1,fun _ => 0,fun _ => ⟨0,0,0⟩,by simp,by simp [Fits]⟩
  exact complete b (initial c) (by simp) (h.2 c)

end VetFn

namespace VetSource
open VetAccess

-- The structural checker establishes safety and cleanup for this family
-- irrespective of allocation size, valid suffix offset, or iteration count.
def walk (n k : Nat) := scope 0 (seq (act (.make 0 n))
  (unwind 0 (loop (scope 1 (seq (borrow 1 0 k none) (indexed 1))))))

theorem walk_checks (n k : Nat) (positive : 0 < n) (off : k ≤ n) :
    safe (walk n k) = true ∧ clean (walk n k) = true := by
  simp [walk, safe, clean, scope, seq, act, unwind, loop, borrow, indexed,
    Action.test, State.make, State.drop, State.put, State.hide, State.size,
    State.active, useSlot, State.get, accept, VetAccess.check, subview, positive, Nat.not_lt_of_ge off,
    Nat.add_sub_of_le off]

end VetSource
