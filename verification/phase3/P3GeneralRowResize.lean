import P3GeneralRowDelivered

namespace Production.Standard.General.History.Origins.Storage.Growth
open PartC
open Contracts.Rows.Caller Resolved.Core.Transfer.Lists
set_option autoImplicit false

-- This caller profile has no active loan or pin when allocating.
-- Check freshness on the physical heap, independently of the script.
def available (h : Heap) : Bool :=
  h.shared.loans.isEmpty && h.shared.pins.isEmpty &&
    h.shared.objects.all fun x => decide (x.1.generation < h.next)

theorem grant {h} (ok : available h) (key : Nat) : Space.Grantable h key := by
  simp [available] at ok
  exact ⟨fun x => ok.2 x.1 x.2,by simp [freeOfLoans,ok.1.1,ok.1.2]⟩

-- A reserve with old storage must account for every live row and
-- every individual pointer. Check the actual allocation and all heap
-- components, including the generation, not just the array of bytes.
def changed (r : Row) (dst : Site) (old : Window) (xs : List Window) :
    Option Window := do
  let v ← load r.before old xs
  guard (available r.before)
  guard (old.size = xs.length*16 ∧ capacity xs.length * 16 < 2^63)
  let need := capacity xs.length * 16
  let (fresh,h) := replaceBlock r.before old.base dst.2.1 0 (Space.extend v need)
  guard (h = r.after)
  return fresh

structure Resize (r : Row) (old fresh : Window) (xs : List Window)
    (v out : PartC.Value) : Prop where
  before : Loaded r.before (some old) v xs
  full : v.bits.length = xs.length*16
  action : Space.Reserve r.before (some old) v (capacity xs.length*16)
    true r.after (some fresh) out
  after : Loaded r.after (some fresh) out xs
  expired : ∀ ref, sameAllocation old.base ref → ¬live r.after.shared ref
  rows : ∀ u ∈ xs, Authority.CanEnd r.after u ∧
    r.after.shared.objects.lookup u.base = r.before.shared.objects.lookup u.base ∧
    r.after.shared.owners.lookup u.base = r.before.shared.owners.lookup u.base

theorem moved {r dst old xs fresh} (ok : changed r dst old xs = some fresh) :
    ∃ v out, Resize r old fresh xs v out := by
  unfold changed at ok
  obtain ⟨v,read,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,availableNow,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,limit,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,same,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  have entry := loaded read
  have avail : available r.before := by simpa [guard,failure] using availableNow
  have bound : old.size = xs.length*16 ∧ capacity xs.length * 16 < 2^63 := by
    simpa [guard,failure] using limit
  have full : v.bits.length = xs.length*16 := (Space.length entry.backing).symm.trans bound.1
  have larger : v.bits.length < capacity xs.length * 16 := by unfold capacity; omega
  unfold load at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,owner,_⟩ := Option.bind_eq_some_iff.mp read
  simp [guard,failure,Flow.endableIff] at owner
  have access : Space.Accessible r.before (some old) := by
    intro b eq; cases eq; exact owner.2
  let out := Space.extend v (capacity xs.length * 16)
  let pair := replaceBlock r.before old.base dst.2.1 0 out
  have eq : pair.2 = r.after := by simp [guard,failure] at same; exact same
  have action : Space.Reserve r.before (some old) v (capacity xs.length*16)
      true r.after (some pair.1) out := by
    rw [← eq]
    exact .grow larger access dst.2.1 (grant avail _)
  refine ⟨v,out,entry,full,action,reserved entry action bound.2,
    Space.expires entry.backing action larger,?_⟩
  intro u mem
  obtain ⟨hold,away⟩ := entry.owned u mem
  obtain ⟨now,_,obj,ticket⟩ := Space.frame hold away action
  exact ⟨now,obj,ticket⟩

end Production.Standard.General.History.Origins.Storage.Growth
