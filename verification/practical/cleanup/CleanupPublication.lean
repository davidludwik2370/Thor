import CleanupFrame

namespace Practical.Cleanup.Publication
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false

theorem single {α β : Type} {f : α → β} {ls : List α} (ok : (ls.map f).Nodup)
    {a b : α} (x : a ∈ ls) (y : b ∈ ls) (eq : f a = f b) : a = b := by
  induction ls with
  | nil => contradiction
  | cons h t ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp ok
    rcases List.mem_cons.mp x with rfl|seen <;> rcases List.mem_cons.mp y with rfl|later
    · rfl
    · exact (no (List.mem_map.mpr ⟨_,later,eq.symm⟩)).elim
    · exact (no (List.mem_map.mpr ⟨_,seen,eq⟩)).elim
    · exact ih tail seen later

variable {entry h : Heap} {vs : List Value} {xs : Pure.Ledger} {c : Proposal}

theorem inventory (ok : Ready entry h vs xs c) : Inventory h vs (deliver c) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p a hit
    obtain ⟨l,mem,rfl,rfl⟩ := coveredLeft ok.start ok.deep hit
    exact ⟨l.sent,List.mem_map_of_mem (f := Link.sent) mem,rfl,ok.dst l mem⟩
  · intro p b hit
    obtain ⟨l,mem,rfl,rfl⟩ := coveredRight ok.start ok.deep hit
    exact ⟨l.sent,List.mem_map_of_mem (f := Link.sent) mem,rfl,ok.src l mem⟩
  · intro d used
    obtain ⟨l,mem,rfl⟩ := List.mem_map.mp used
    exact ⟨l.path,ok.src l mem,ok.dst l mem⟩
  · intro p q a b hp hq same
    obtain ⟨x,left,rfl,rfl⟩ := coveredRight ok.start ok.deep hp
    obtain ⟨y,right,rfl,rfl⟩ := coveredRight ok.start ok.deep hq
    have sep : (c.links.map (fun z => origin z.sent.published.base)).Nodup := by
      simpa [deliver,Function.comp_def] using ok.paid.separate
    exact congrArg Link.path (single sep left right same)

theorem equivalent (ok : Ready entry h vs xs c) :
    published h c.caller (deliver c).owners vs c.results := by
  refine ⟨related c.links,?_,?_,pairwise (f := roots c.links) (rel := payload (related c.links))
    (fun _ _ _ matched => preserved matched) ok.start⟩
  · rintro a b ⟨l,mem,rfl,rfl⟩
    have orig := ok.paid.inside _ (List.mem_map_of_mem (f := Link.sent) mem)
    have dst := ok.paid.outside _ (List.mem_map_of_mem (f := Link.sent) mem)
    obtain ⟨x,y,hx,hy,eq⟩ := bodies (ok.deep l mem)
    exact ⟨orig.2.1.trans dst.2.1.symm,x,y,hx,hy,preserved eq⟩
  · intro d seen
    obtain ⟨l,mem,rfl⟩ := List.mem_map.mp seen
    exact ⟨l,mem,rfl,rfl⟩

-- Exact accounting in the resumed caller. The union of the object and
-- ticket tables cannot contain a forgotten scratch allocation.
theorem survivor (ok : accepts entry h vs xs c) {r : Ref}
    (new : entry.next ≤ r.generation)
    (seen : r ∈ c.caller.shared.objects.map Prod.fst ∨ r ∈ c.caller.shared.owners.map Prod.fst) :
    ∃ p, At c.caller c.results p r :=
  Functions.reachable (ready ok).restored (inventory (ready ok)) new seen

theorem releasable (ok : accepts entry h vs xs c) {p r} (hit : At c.caller c.results p r) :
    ∃ w, w.base = r ∧ entry.next ≤ w.base.generation ∧ Authority.CanEnd c.caller w := by
  have good := ready ok
  obtain ⟨l,mem,_,base⟩ := coveredRight good.start good.deep hit
  exact ⟨_,base,(good.paid.outside _ (List.mem_map_of_mem (f := Link.sent) mem)).1,
    good.clear l mem⟩

end Practical.Cleanup.Publication
