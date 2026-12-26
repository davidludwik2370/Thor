import P3GeneralRowCapacity

/- The header lives in the list, but its elements stay at the
   producer's address. Only the ticket for that payload changes. -/
namespace Production.Standard.General.Resolved.Core.Transfer.Lists
open PartC Control
set_option autoImplicit false

def written (h : Heap) (outer w : Window) (t : Nat) (raw : Value) : Heap :=
  let issued := Flow.reissue h w.base t
  {issued with shared.objects := Binding.update h.shared.objects outer.base raw}

variable {h : Heap} {outer w u : Window} {v new : Value} {t : Nat}

theorem stored (back : Space.Backed h (some outer) v) {raw : Value} {i : Nat}
    (room : i + raw.bits.length ≤ v.bits.length) (w t) :
    writeWindow 8 (Flow.reissue h w.base t) outer i raw =
      some (written h outer w t (Production.overwrite 8 v i raw)) := by
  have zero := back.1.1
  have base : Production.origin outer.base = outer.base :=
    congrArg (fun offset => {outer.base with offset}) zero.symm
  have entry := back.2
  simp [writeWindow,back.1.2.1,readable,base,Flow.reissue,entry,
    zero,Space.length back,room,guard,written,Binding.update]

theorem freshWrite (good : Fresh h) (outer w t new) :
    Fresh (written h outer w t new) := by
  intro x mem
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp mem
  split
  · rename_i eq
    rw [← beq_iff_eq.mp eq]
    exact good y m
  · exact good y m

theorem keys {a b : Ref} (away : ¬sameAllocation a b) : a ≠ b :=
  fun eq => away (by rw [eq]; exact ⟨rfl,rfl⟩)

theorem backingWrite (back : Space.Backed h (some outer) v)
    (away : ¬sameAllocation w.base outer.base) (size : new.bits.length = v.bits.length) (t) :
    Space.Backed (written h outer w t new) (some outer) new := by
  obtain ⟨key,held,ticket⟩ := back.1.2.2.1
  have found := Binding.replacement back.2 new
  exact ⟨⟨back.1.1,back.1.2.1,⟨key,held,(Binding.ticketAway (keys away).symm h t).trans ticket⟩,
    ⟨new,found,(Space.length back).trans size.symm⟩⟩,found⟩

theorem prior (owned : Authority.CanEnd h u) (outside : ¬sameAllocation u.base outer.base)
    (apart : ¬sameAllocation u.base w.base) (t new) :
    Authority.CanEnd (written h outer w t new) u ∧
      (written h outer w t new).shared.objects.lookup u.base = h.shared.objects.lookup u.base := by
  obtain ⟨⟨zero,write,⟨key,held,ticket⟩,⟨old,entry,size⟩⟩,free⟩ := owned
  have same := Binding.unchanged (keys outside).symm h.shared.objects new
  exact ⟨⟨⟨zero,write,⟨key,held,(Binding.ticketAway (keys apart) h t).trans ticket⟩,
    ⟨old,same.trans entry,size⟩⟩,free⟩,same⟩

theorem transferred (full : Authority.CanEnd h w) (outside : ¬sameAllocation w.base outer.base)
    (t new) :
    Authority.CanEnd (written h outer w t new) (Flow.successor w t) ∧
      (written h outer w t new).shared.objects.lookup w.base = h.shared.objects.lookup w.base := by
  obtain ⟨⟨zero,write,_,⟨old,entry,size⟩⟩,free⟩ := full
  have same := Binding.unchanged (keys outside).symm h.shared.objects new
  exact ⟨⟨⟨zero,write,⟨t+1,rfl,by simp [written,Flow.reissue,Flow.successor]⟩,
    ⟨old,same.trans entry,size⟩⟩,free⟩,same⟩

theorem revoked {a : Lifetime.AccessPath} (same : Production.origin a.allocation.base = w.base)
    (old : a.epoch = some t) (h outer new) :
    ¬a.current (written h outer w t new) := Lifetime.expired same old h

end Production.Standard.General.Resolved.Core.Transfer.Lists
