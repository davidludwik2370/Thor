import StorageBranches

namespace Practical.Storage
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Practical.Own
set_option autoImplicit false

-- Both presence and the captured ticket are preserved for bystanders.
-- In particular, this works for static data with no owner table entry.
def Frame (h k : Heap) (r : Ref) :=
  k.shared.objects.lookup (origin r) = h.shared.objects.lookup (origin r) ∧
  k.shared.owners.lookup (origin r) = h.shared.owners.lookup (origin r)

theorem frame_live {h k : Heap} {a : AccessPath} (same : Frame h k a.allocation.base) :
    (a.current k ↔ a.current h) ∧ (a.allocation.present k.shared ↔ a.allocation.present h.shared) ∧
    (Fits k a ↔ Fits h a) ∧
    (selected k a).life (idOf a) = (selected h a).life (idOf a) := by
  have mem : idOf a ∈ inventory k ↔ idOf a ∈ inventory h := by
    rw [inventory_iff,inventory_iff]
    simp only [AccessPath.current,same.1,same.2]
  simp only [AccessPath.current,Window.present,Fits,selected,mem,same.1,same.2]
  exact ⟨trivial,trivial,trivial,trivial⟩

theorem lookup_away {α : Type} (xs : List (Ref × α)) {r s : Ref}
    (away : ¬sameAllocation r s) :
    (xs.filter (fun p => !decide (sameAllocation p.1 s))).lookup r = xs.lookup r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases equals : r = x.1
    · subst r
      rw [List.filter_cons_of_pos (by simp [away])]
      simp [List.lookup]
    · have diff : (r == x.1) = false := beq_eq_false_iff_ne.mpr equals
      by_cases hit : sameAllocation x.1 s
      · rw [List.filter_cons_of_neg (by simp [hit])]
        simpa only [List.lookup,diff,Bool.false_eq_true,↓reduceIte] using ih
      · rw [List.filter_cons_of_pos (by simp [hit])]
        simpa only [List.lookup,diff,Bool.false_eq_true,↓reduceIte] using ih

theorem retired_frame (h : Heap) {r s : Ref} (away : ¬sameAllocation r s) :
    Frame h (retire h s) r :=
  ⟨lookup_away _ (r := origin r) away,lookup_away _ (r := origin r) away⟩

theorem allocated_frame {h : Heap} {r : Ref} (before : r.generation < h.next) (slot ticket v) :
    Frame h (claim h slot ticket v).2 r := by
  have ne : origin r ≠ (⟨slot,h.next,0⟩ : Ref) := fun eq =>
    Nat.ne_of_lt before (congrArg Ref.generation eq)
  simp [Frame,claim,List.lookup,beq_eq_false_iff_ne.mpr ne]

theorem end_frame {h k : Heap} {r : Ref} {w : Window}
    (done : Production.Authority.End h w k) (away : ¬sameAllocation r w.base)
    (before : r.generation < h.next) : Frame h k r := by
  cases done with
  | release => exact retired_frame _ away
  | relocate ready slot ticket v =>
    have first := retired_frame h away
    have second := allocated_frame (h := retire h w.base) (r := r) before slot ticket v
    exact ⟨second.1.trans first.1,second.2.trans first.2⟩

theorem reserve_frame {h k : Heap} {old next v need ok out} {a : AccessPath}
    (step : Space.Reserve h old v need ok k next out) (apart : Space.apart old a.allocation)
    (valid : a.allocation.present h.shared) :
    Frame h k a.allocation.base ∧ Space.apart next a.allocation := by
  cases step with
  | enough | refused => exact ⟨⟨rfl,rfl⟩,apart⟩
  | grow short accessible key grant =>
    obtain ⟨cell,found,_⟩ := valid
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
    have before : a.allocation.base.generation < h.next :=
      grant.1 (origin a.allocation.base,cell) (by rw [eq]; simp)
    constructor
    · cases old with
      | none => exact allocated_frame before _ _ _
      | some w =>
        have gone := retired_frame h (apart w rfl)
        have newFrame := allocated_frame (h := retire h w.base) (r := a.allocation.base)
          before key 0 (Space.extend v need)
        exact ⟨newFrame.1.trans gone.1,newFrame.2.trans gone.2⟩
    · intro b e
      cases e
      cases old <;> exact fun overlap => Nat.ne_of_lt before overlap.2

theorem allocated {h : Heap} (slot ticket : Nat) (v : Value)
    (grant : Space.Grantable h slot) (s route) :
    let q := claim h slot ticket v
    let a := title s route q.1
    Fresh q.2 ∧ ¬live h.shared q.1.base ∧
    (selected q.2 a).life (idOf a) = .live ∧
    Own.Source.Binding q.2 (selected q.2 a) (idOf a) a ∧
    Own.Source.Layout q.2 (selected q.2 a) a := by
  have owner : Production.Authority.CanEnd (claim h slot ticket v).2 (claim h slot ticket v).1 :=
    ⟨⟨rfl,rfl,⟨ticket,rfl,by simp [claim]⟩,v,by simp [claim],rfl⟩,grant.2⟩
  obtain ⟨cur,present⟩ := held owner.1 s route
  have fit := present_fit (a := title s route (claim h slot ticket v).1) present
  have fresh := claimFresh grant.1 slot ticket v
  exact ⟨fresh.1,fresh.2,live_iff.mpr ⟨cur,v,by simp [title,claim,origin]⟩,
    binding fit,layout owner s route⟩

-- Moving an owner invalidates the former ticket even though address,
-- bytes and allocation generation have not changed.
theorem handed {h : Heap} {w : Window} {t : Nat} (owner : Production.Authority.CanEnd h w)
    (ticket : w.owner = some t) :
    let moved := Standard.Flow.reissue h w.base t
    Production.Authority.CanEnd moved (Standard.Flow.successor w t) ∧
    moved.shared.objects = h.shared.objects ∧
    ∀ a : AccessPath, sameAllocation a.allocation.base w.base → a.current h →
      (selected moved a).life (idOf a) = .dead ∧ ∀ i n, ¬a.read moved i n := by
  obtain ⟨u,tokenEq,tag⟩ := owner.1.2.2.1
  cases ticket.symm.trans tokenEq
  refine ⟨⟨⟨owner.1.1,owner.1.2.1,⟨t+1,rfl,by simp [Standard.Flow.reissue,
    Standard.Flow.successor]⟩,owner.1.2.2.2⟩,owner.2⟩,rfl,?_⟩
  intro a same cur
  have base : origin a.allocation.base = w.base := by
    calc
      _ = origin w.base := by simp [origin,same.1,same.2]
      _ = w.base := root_eq owner.1
  have heldOld : a.epoch = some t := cur.symm.trans (by rw [base]; exact tag)
  have old := Lifetime.expired base heldOld h
  have miss : idOf a ∉ inventory (Standard.Flow.reissue h w.base t) :=
    fun mem => old (inventory_iff.mp mem).1
  exact ⟨by simp [selected,miss],fun i n read => old read.1⟩

theorem revoked {h k : Heap} {a : AccessPath} {w : Window} (fresh : Fresh h)
    (event : Production.Authority.End h w k) (same : sameAllocation w.base a.allocation.base) :
    (selected k a).life (idOf a) = .dead ∧ Fits k a ∧ ∀ i n, ¬a.read k i n :=
  expired (Production.Authority.revoked fresh event same)

end Practical.Storage
