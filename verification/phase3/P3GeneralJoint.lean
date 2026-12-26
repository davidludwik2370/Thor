import P3GeneralAgreement

/- Reason about all demands on one frame. The conditional choice is
   taken from the observed exit. No new outcome or fresh history can
   be chosen for a second clause. -/
namespace Production.Standard.General.Agreement
open PartC Lifetime History Contracts
set_option autoImplicit false

variable {s : Summary} {f : Frame} {a : AccessPath} {dst : Component}
  {active : Prop} {d : Contracts.Demand}

theorem location (done : install f a dst active) :
    ∃ x ∈ f.inputs, x.component = dst ∧ slots f x ∧ 0 < x.path.allocation.size := by
  obtain ⟨x,mem,eq,_,_,_,size,safe,_⟩ := done
  exact ⟨x,mem,eq,safe,size⟩

theorem distinctPlaces {b other test} (first : install f a dst active)
    (second : install f b other test) (different : dst ≠ other) :
    ∃ x ∈ f.inputs, ∃ y ∈ f.inputs, x.component = dst ∧ y.component = other ∧
      separateRanges x.path.allocation y.path.allocation ∧
      x.path.allocation.base ≠ y.path.allocation.base := by
  obtain ⟨x,l,rfl,clear,sx⟩ := location first
  obtain ⟨y,r,rfl,_,sy⟩ := location second
  have sep := (clear y r (Ne.symm different)).1 _ (List.mem_cons_self ..)
  refine ⟨x,l,y,r,rfl,rfl,sep,?_⟩
  intro eq
  have order := sep (by rw [eq]; exact ⟨rfl,rfl⟩)
  rw [eq] at order
  omega

theorem addedOne {x : Argument} {v : Window}
    (yes : s.demands.any fun t => t.destination == some x.component)
    (after : x.finalContents = x.contents ++ [v]) :
    added s x = [⟨Production.origin v.base,x.component.binder⟩] := by
  simp [added,yes,after]

theorem unchanged {x : Argument} (same : x.finalContents = x.contents) :
    added s x = [] := by simp [added,same]

theorem obligation (good : Holds s f) (member : d ∈ s.demands)
    (takeOwner : d.clause.kind = .take) (target : d.destination = some dst) :
    ∃ x ∈ f.inputs, x.component = dst ∧
      (matchesGuard f.flag d.clause.test →
        ∃ w, w.owns f.after.shared ∧ x.finalContents = x.contents ++ [w] ∧
          (⟨Production.origin w.base,dst.binder⟩ : Pure.Debt) ∈ receipts s f) ∧
      (¬matchesGuard f.flag d.clause.test → added s x = []) := by
  obtain ⟨source,_,_,req⟩ := good.inputs d member
  have result := req.2.2.2
  simp only [takeOwner,target,take] at result
  obtain ⟨x,mem,eq,_,_,_,_,_,_,_,_,_,on,off⟩ := result.2.2
  refine ⟨x,mem,eq,fun yes => ?_,fun no => unchanged (off no)⟩
  obtain ⟨w,sent,stored⟩ := on yes
  have selected : s.demands.any fun t => t.destination == some x.component :=
    List.any_eq_true.mpr ⟨d,member,by simp [eq,target]⟩
  refine ⟨w,sent.2.1,stored,List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨x,mem,?_⟩))⟩
  rw [addedOne selected stored,eq]
  exact List.mem_singleton_self _

-- An empty continuation must return a true current owner. An alias with
-- the same base, a short view, or the old pre-transfer ticket cannot pay.
theorem mustKeep {debt : Pure.Debt} {returned}
    (mem : debt ∈ receipts s f) (endNow : f.later = [])
    (settled : accounts s f returned) :
    ∃ w ∈ returned, Authority.CanEnd f.after w ∧ Production.origin w.base = debt.generation := by
  obtain ⟨left,run,ok⟩ := settled
  rw [endNow] at run ok
  cases run
  obtain ⟨w,live,key⟩ := ok _ mem
  obtain ⟨there,can⟩ := List.mem_filter.mp live
  exact ⟨w,there,Flow.endableIff.mp can,key⟩

theorem releaseNeeded (good : Holds s f) (member : d ∈ s.demands)
    (takeOwner : d.clause.kind = .take) (target : d.destination = some dst)
    (yes : matchesGuard f.flag d.clause.test) (endNow : f.later = []) :
    ¬accounts s f [] := by
  obtain ⟨_,_,_,on,_⟩ := obligation good member takeOwner target
  obtain ⟨_,_,_,owed⟩ := on yes
  intro paid
  obtain ⟨_,no,_⟩ := mustKeep owed endNow paid
  contradiction

end Production.Standard.General.Agreement
