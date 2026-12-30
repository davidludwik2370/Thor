import StorageEffects
import P3GeneralSpecCustody
import P3GeneralTraceRowSource

namespace Practical.Storage
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Practical.Own
open Production.Standard.General.Resolved.Core.Transfer.Lists
open Production.Standard.General.History.SourcePlace.Calls.Rows
set_option autoImplicit false

-- Capacity follows the actual byte result. Refused growth preserves the
-- old capacity even if the requested number of slots is much larger.
def resized (a : Spec.Custody.Inventory) (storage : Option Window) (n : Nat) :
    Spec.Custody.Inventory := {a with storage, capacity := n}

theorem custody {h k : Heap} {a : Spec.Custody.Inventory} {raw need unit ok next out}
    (entry : Spec.Custody.valid h a) (back : Space.Backed h a.storage raw)
    (units : raw.bits.length = a.capacity * unit) (positive : 0 < unit)
    (step : Space.Reserve h a.storage raw (need*unit) ok k next out) :
    Spec.Custody.reserve unit need ok h k a
      (resized a next (if ok then max a.capacity need else a.capacity)) := by
  obtain ⟨cur,present,count,pairwise,members,outer⟩ := entry
  obtain ⟨frame,away⟩ := reserve_frame (a := a.descriptor) step
    (fun b e => (outer b e).2) present
  have extent : out.bits.length = (if ok then max a.capacity need else a.capacity) * unit := by
    cases ok with
    | false =>
      have eq := (Space.refusal step).2.2.2
      simpa [eq] using units
    | true =>
      rw [Space.available step,units,ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      rcases Nat.le_total a.capacity need with le | le
      · rw [Nat.max_eq_right le,Nat.max_eq_right (Nat.mul_le_mul_right unit le)]
      · rw [Nat.max_eq_left le,Nat.max_eq_left (Nat.mul_le_mul_right unit le)]
  have rows : ∀ w ∈ a.items, w.owns k.shared ∧ Space.apart next w ∧
      k.shared.objects.lookup w.base = h.shared.objects.lookup w.base := by
    intro w mem
    obtain ⟨own,_,disjoint⟩ := members w mem
    obtain ⟨t,wt,seen⟩ := own.2.2.1
    obtain ⟨v,found,size⟩ := own.2.2.2
    have existsBlock : w.present h.shared := ⟨v,by rw [root_eq own]; exact found,
      by simp [own.1,size]⟩
    obtain ⟨⟨same,owner⟩,apart⟩ := reserve_frame
      (a := title a.descriptor.localSlot [] w) step disjoint existsBlock
    change k.shared.objects.lookup (origin w.base) = h.shared.objects.lookup (origin w.base) at same
    change k.shared.owners.lookup (origin w.base) = h.shared.owners.lookup (origin w.base) at owner
    rw [root_eq own] at same owner
    exact ⟨⟨own.1,own.2.1,⟨t,wt,owner.trans seen⟩,v,same.trans found,size⟩,apart,same⟩
  have after := (Space.preserved back step).1
  have valid : Spec.Custody.valid k
      (resized a next (if ok then max a.capacity need else a.capacity)) := by
    obtain ⟨current,bytes,_⟩ := frame_live (a := a.descriptor) frame
    refine ⟨current.mpr cur,bytes.mpr present,?_,pairwise,?_,?_⟩
    · cases ok <;> simp [resized,count,Nat.le_trans count (Nat.le_max_left a.capacity need)]
    · intro w mem
      exact ⟨(rows w mem).1,(members w mem).2.1,(rows w mem).2.1⟩
    · intro b eq
      change next = some b at eq
      rw [eq] at after
      exact ⟨after.1,away b eq⟩
  exact ⟨⟨cur,present,count,pairwise,members,outer⟩,valid,positive,rfl,rfl,
    raw,out,back,after,units,extent,step,fun w mem => (rows w mem).2.2⟩

def active (h : Heap) (a : AccessPath) :=
  a.current h ∧ a.allocation.present h.shared

theorem life_active {h : Heap} {a : AccessPath} (yes : active h a) :
    (selected h a).life (idOf a) = .live := by
  obtain ⟨cur,v,found,_⟩ := yes
  exact live_iff.mpr ⟨cur,v,found⟩

theorem old_view {h k : Heap} {a : AccessPath} {old : Window} {v need ok next out}
    (back : Space.Backed h (some old) v) (step : Space.Reserve h (some old) v need ok k next out)
    (same : sameAllocation old.base a.allocation.base) (was : active h a) :
    Fits k a ∧ ((selected k a).life (idOf a) = .live ↔ ok = false ∨ need ≤ v.bits.length) ∧
    ((selected k a).life (idOf a) = .dead ↔ ok = true ∧ v.bits.length < need) := by
  cases step with
  | enough le =>
    exact ⟨present_fit was.2,by simp [life_active was,le],by simp [life_active was,le]⟩
  | refused short =>
    exact ⟨present_fit was.2,by simp [life_active was],by simp [life_active was]⟩
  | grow short access key grant =>
    have gone := revokeAllViews grant.1
      (Production.Authority.ownerLive (w := old) (h := h) ⟨back.1,access _ rfl⟩)
      same key 0 (Space.extend v need)
    obtain ⟨dead,fit,_⟩ := expired (a := a) gone
    exact ⟨fit,by simp [Space.replace,dead,Nat.not_le.mpr short],by simp [Space.replace,dead,short]⟩

-- Reconstruct the same view from the packed bytes in each heap. The
-- precondition includes the *initial* contents only, never a second
-- valid row inventory or an assumption about post-reserve reachability.
theorem retained_row {h k : Heap} {outer : Window} {v xs need ok next out i w}
    (entry : Loaded h (some outer) v xs)
    (step : Space.Reserve h (some outer) v (need*16) ok k next out)
    (size : need*16 < 2^63) (hit : xs[i]? = some w) (dst : Site) :
    ∃ fresh a, next = some fresh ∧ readAt h dst outer i w = some a ∧
      readAt k dst fresh i w = some a ∧ active k a ∧ a.allocation.owner = none ∧
      a.allocation.base = w.base ∧ a.allocation.size = w.size ∧
      (selected k a).life (idOf a) = .live ∧
      Own.Source.Binding k (selected k a) (idOf a) a ∧
      Own.Source.Layout k (selected k (title a.localSlot [] w)) (title a.localSlot [] w) ∧
      k.shared.objects.lookup w.base = h.shared.objects.lookup w.base := by
  have kept := reserved entry step size
  obtain ⟨fresh,rfl⟩ : ∃ fresh, next = some fresh := by
    cases step with
    | enough | refused => exact ⟨outer,rfl⟩
    | grow => exact ⟨_,rfl⟩
  obtain ⟨a,before,_,_,_,_,_,_,_,_,first⟩ := obtained entry hit dst
  obtain ⟨b,after,_,_,_,cur,base,len,borrowed,_,second⟩ := obtained kept hit dst
  have same := first.trans second.symm
  cases same
  obtain ⟨own,apart⟩ := entry.owned w (List.mem_of_getElem? hit)
  obtain ⟨ready,_,bytes,_⟩ := Space.frame own apart step
  obtain ⟨v',seen,n⟩ := ready.1.2.2.2
  have act : active k a := ⟨cur,v',by rw [base,root_eq ready.1];exact seen,
    by rw [base,len,ready.1.1,n,Nat.zero_add]; exact Nat.le_refl _⟩
  exact ⟨fresh,a,rfl,before,after,act,borrowed,base,len,life_active act,binding (present_fit act.2),
    layout ready _ _,bytes⟩

end Practical.Storage
