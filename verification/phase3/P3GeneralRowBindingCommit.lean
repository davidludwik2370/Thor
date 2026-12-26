import P3GeneralRowBindingStore

namespace Production.Standard.General.Resolved.Core.Transfer.Binding
open PartC Control Contracts.Rows
set_option autoImplicit false

-- This is a constructive delivery property. Neither the physical
-- write nor a successful lookup of the new ticket is a premise.
theorem deliveredSlot {s : Transfer.Slot} {w : Window} {h es}
    (entry : ready h ⟨w,s⟩) (on : Contracts.Rows.delivered es) :
    ∃ k q t, perform s h w es = some (k,some q) ∧
      w.owner = some t ∧ q = capture s.part.base w (t+1) ∧
      recover s k q = some q.owner ∧
      k.shared.objects.lookup w.base = h.shared.objects.lookup w.base ∧
      ∀ old raw, claimAt k old raw (capture old w t) = none := by
  obtain ⟨full,aligned,fits,canWrite,_,away,block,occupied,free⟩ := conditions entry
  dsimp only at *
  obtain ⟨⟨zero,editable,⟨t,tk,held⟩,⟨val,object,count⟩⟩,loans⟩ := full
  obtain ⟨size,epoch,found,bound⟩ := atEntry.mp occupied
  let q := capture s.part.base w (t+1)
  let g := Flow.reissue h w.base t
  have owns : Authority.CanEnd g q.owner :=
    ⟨⟨zero,rfl,⟨_,rfl,by simp [g,Flow.reissue,q,Receipt.owner,capture]⟩,⟨val,object,count⟩⟩,loans⟩
  obtain ⟨raw,img,_⟩ := Option.bind_eq_some_iff.mp (restore (q := q) owns aligned fits)
  obtain ⟨_,width,_⟩ := layout img
  let new := Production.overwrite 8 block s.part.base.offset raw
  let k : Heap := {g with shared.objects := update g.shared.objects (Production.origin s.part.base) new}
  have payload : k.shared.objects.lookup w.base = h.shared.objects.lookup w.base :=
    unchanged away _ _
  have now : Authority.CanEnd k q.owner :=
    ⟨⟨zero,rfl,⟨_,rfl,by simp [k,g,Flow.reissue,q,Receipt.owner,capture]⟩,
      ⟨val,payload.trans object,count⟩⟩,loans⟩
  obtain ⟨actual,wr,len,receiveIt⟩ := atDestination (q := q) now aligned fits free
  have installed : install k q.atSlot block q = some new := by
    have space : available block q.atSlot.offset := free
    simp [install,space,Flow.endableIff,now,img,guard]
    rfl
  have eq := Option.some.inj (wr.symm.trans installed)
  subst actual
  have current : s.contents k = some new := by
    refine atEntry.mpr ⟨size,epoch.trans (ticketAway away h t).symm,
      replacement found _,?_⟩
    rw [len]
    exact bound
  refine ⟨k,q,t,?_,tk,rfl,?_,payload,?_⟩
  · have allowed : Flow.endable h w :=
      Flow.endableIff.mpr ⟨⟨zero,editable,⟨t,tk,held⟩,⟨val,object,count⟩⟩,loans⟩
    have read : readable g s.part 0 raw.bits.length = some (block,s.part.base.offset) := by
      have hit : g.shared.objects.lookup (Production.origin s.part.base) = some block := found
      simp [readable,hit,size,width,bound,guard]
    change image (capture s.part.base w (t+1)) = some raw at img
    unfold g at read
    simp [perform,allowed,on,away,occupied,free,tk,img,writeWindow,canWrite,read,guard]
    simp [k,g,new,update,q]
  · simp [recover,canWrite,current]
    exact receiveIt
  · intro old raw'
    apply revoked
    simp [k,g,Flow.reissue,capture]

theorem both {α : Type} {p x d vars n h} {actuals : List (Actual α)} {pair}
    (checked : Contracts.Rows.Checked p x d)
    (call : prepare p d vars n h actuals = some pair) :
    ∃ dst, d.destination = some dst ∧
      let send := route [(dst.binder,pair.slot)] dst h pair.owner (x.actions d.input.binder)
      (d.active (outcome x) = false → send = some (h,none)) ∧
      (d.active (outcome x) = true →
        ∃ k q t, send = some (k,some q) ∧ pair.owner.owner = some t ∧
          q = capture pair.slot.part.base pair.owner (t+1) ∧
          recover pair.slot k q = some q.owner ∧
          k.shared.objects.lookup pair.owner.base = h.shared.objects.lookup pair.owner.base ∧
          ∀ old raw, claimAt k old raw (capture old pair.owner t) = none) := by
  obtain ⟨take,_,dst,_,target,_,_,good⟩ := prepareIff.mp call
  have sent : moved dst (x.actions d.input.binder) = some (d.active (outcome x)) := by
    simpa [correct,take,target] using checked.agrees
  have eq := fromExit checked take target (binds := [(dst.binder,pair.slot)])
    (s := pair.slot) (by simp) (conditions good).1
  refine ⟨dst,target,eq.2.1,?_⟩
  intro yes
  rw [eq.1]
  exact deliveredSlot good ((receipt sent).trans yes)

end Production.Standard.General.Resolved.Core.Transfer.Binding
