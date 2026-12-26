import P3GeneralReserve

namespace Production.Standard.General.Space
open PartC Contracts.Containers
set_option autoImplicit false

variable {h k : Heap} {old next : Option Window} {v out : Value} {need : Nat} {ok : Bool}

theorem length {w : Window} (present : Backed h (some w) v) :
    w.size = v.bits.length := by
  obtain ⟨⟨_,_,_,⟨_,stored,size⟩⟩,found⟩ := present
  cases stored.symm.trans found
  exact size

theorem unrelated {w : Window} {key} (liveEntry : Authority.CanEnd h w)
    (fresh : Fresh h) :
    ¬sameAllocation w.base ⟨key,h.next,0⟩ := by
  obtain ⟨p,mem,_,gen⟩ := Authority.ownerLive liveEntry
  intro overlap
  exact Nat.ne_of_lt (fresh p mem) (gen.trans overlap.2)

-- A row has its own storage and ticket. Neither the outer block nor
-- the physical address requested from the allocator can displace it.
theorem frame {w : Window} (owned : Authority.CanEnd h w) (other : apart old w)
    (action : Reserve h old v need ok k next out) :
    Authority.CanEnd k w ∧ apart next w ∧
      k.shared.objects.lookup w.base = h.shared.objects.lookup w.base ∧
      k.shared.owners.lookup w.base = h.shared.owners.lookup w.base := by
  cases action with
  | enough | refused => exact ⟨owned,other,rfl,rfl⟩
  | grow _ _ key good =>
    have different := unrelated (key := key) owned good.1
    have unequal : w.base ≠ (⟨key,h.next,0⟩ : Ref) :=
      fun eq => different (by rw [eq]; exact ⟨rfl,rfl⟩)
    have away : apart (some (replace h old key (extend v need)).1) w := by
      intro dest bound
      cases bound
      cases old <;> exact different
    obtain ⟨⟨zero,write,⟨t,token,held⟩,⟨raw,entry,size⟩⟩,loans⟩ := owned
    let result := (replace h old key (extend v need)).2
    have objects : result.shared.objects.lookup w.base = some raw := by
      cases old with
      | none =>
        simpa [result,replace,claim,List.lookup,beq_eq_false_iff_ne.mpr unequal] using entry
      | some b =>
        simpa [result,replace,replaceBlock,claim,retire,release,List.lookup,
          beq_eq_false_iff_ne.mpr unequal] using outsideLookup entry (other b rfl)
    have owners : result.shared.owners.lookup w.base = some t := by
      cases old with
      | none =>
        simpa [result,replace,claim,List.lookup,beq_eq_false_iff_ne.mpr unequal] using held
      | some b =>
        simpa [result,replace,replaceBlock,claim,retire,release,List.lookup,
          beq_eq_false_iff_ne.mpr unequal] using outsideLookup held (other b rfl)
    exact ⟨⟨⟨zero,write,⟨t,token,owners⟩,⟨raw,objects,size⟩⟩,by cases old <;> exact loans⟩,
      away,objects.trans entry.symm,owners.trans held.symm⟩

-- This rule distinguishes a missing allocation response from the
-- inherited no-op case. A failure can never consume the last free slot.
def reserve (h : Heap) (old : Option Window) (v : Value) (need : Nat)
    (response : Option Nat) : Bool × Heap × Option Window × Value :=
  if need ≤ v.bits.length then (true,h,old,v)
  else match response with
    | none => (false,h,old,v)
    | some key =>
      let raw := extend v need
      let (w,k) := replace h old key raw
      (true,k,some w,raw)

theorem realizes {response : Option Nat}
    (canGrow : v.bits.length < need → ∀ key, response = some key →
      Accessible h old ∧ Grantable h key) :
    let r := reserve h old v need response
    Reserve h old v need r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  unfold reserve
  split
  · rename_i fit
    exact .enough fit
  · rename_i large
    have short := Nat.lt_of_not_le large
    cases response with
    | none => exact .refused short
    | some key =>
      obtain ⟨clear,good⟩ := canGrow short key rfl
      exact .grow short clear key good

end Production.Standard.General.Space
