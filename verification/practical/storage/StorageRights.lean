import StorageSequence

namespace Practical.Storage.Trace
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.Flow History
set_option autoImplicit false

variable {m : Machine} {locate : Resolve m} {q k : Config m} {xs : List Row}

-- These source instructions never acquire or join a concurrent pin.
-- Existing pins and loans still constrain all ownership operations.
theorem holds {e} (tried : Tried m q e) :
    e.after.1.shared.loans = q.1.shared.loans ∧ e.after.1.shared.pins = q.1.shared.pins := by
  obtain ⟨n,tried⟩ := tried
  unfold perform at tried
  cases inst : m.next q.2 n <;> rw [inst] at tried <;> cases tried
  case store p w i rhs next =>
    change (writeWindow m.pointerBytes q.fst w i rhs |>.getD q.fst).shared.loans = _ ∧ _
    cases put : writeWindow m.pointerBytes q.1 w i rhs with
    | none => exact ⟨rfl,rfl⟩
    | some k =>
      obtain ⟨_,stored⟩ := (write_exact put).2
      exact ⟨stored.loans,stored.pins⟩
  all_goals exact ⟨rfl,rfl⟩

theorem geometry (run : Segment locate q xs k) (fresh : Fresh q.1)
    {r : Ref} (before : r.generation < q.1.next) :
    (bytes k.1 r = none ∨ bytes k.1 r = bytes q.1 r) ∧
      k.1.shared.loans = q.1.shared.loans ∧ k.1.shared.pins = q.1.shared.pins := by
  induction run with
  | done => exact ⟨.inr rfl,rfl,rfl⟩
  | more tried ok _ ih =>
    obtain ⟨after,le,what⟩ := step (locate := locate) tried ok fresh before
    obtain ⟨later,loans,pins⟩ := ih after (Nat.lt_of_lt_of_le before le)
    refine ⟨?_,loans.trans (holds tried).1,pins.trans (holds tried).2⟩
    rcases later with lost|kept
    · exact Or.inl lost
    rw [kept]
    cases what with
    | removed _ gone => exact Or.inl gone
    | stayed _ same _ | moved _ _ _ _ same => exact Or.inr same

-- For a previously issued owner, derive the physical part of a whole
-- release check even for an expired alias. Liveness selects the outcome.
theorem title_rights (run : Segment locate q xs k) (fresh : Fresh q.1)
    {w} (initial : endable q.1 w) (s route) :
    let a := title s route w
    Own.Source.Binding k.1 (selected k.1 a) (idOf a) a ∧
    Own.Source.Layout k.1 (selected k.1 a) a ∧
    (a.release k.1 ↔ preserved w.base xs) ∧
    (Vetting.legal k.1 (.transfer w) ↔ preserved w.base xs) := by
  have entry := endableIff.mp initial
  let a := title s route w
  have openAt : active q.1 a := held entry.1 _ _
  obtain ⟨same,loans,pins⟩ := geometry run fresh (older fresh openAt)
  obtain ⟨v,found,size⟩ := entry.1.2.2.2
  obtain ⟨t,mine,_⟩ := entry.1.2.2.1
  have exactSize (u) (eq : k.1.shared.objects.lookup (origin w.base) = some u) :
      w.size = u.bits.length := by
    change bytes k.1 w.base = none ∨ bytes k.1 w.base = bytes q.1 w.base at same
    have seen : bytes k.1 w.base = some u.bits.length := by simp [bytes,eq]
    have was : bytes q.1 w.base = some v.bits.length := by simp [bytes,root_eq entry.1,found]
    rw [seen,was] at same
    exact size.trans (Option.some.inj (same.resolve_left (by simp))).symm
  have clear : freeOfLoans k.1.shared w.base := by
    simpa only [freeOfLoans,loans,pins] using entry.2
  have fit : Fits k.1 a := fun u hit => by
    change w.base.offset + w.size ≤ _
    simp [entry.1.1,exactSize u hit]
  have layoutHere : Own.Source.Layout k.1 (selected k.1 a) a :=
    ⟨fun _ => entry.1.1,fun _ => entry.1.2.1,fun _ => ⟨t,mine,mine⟩,fun _ => exactSize,clear⟩
  have read := (captured run fresh openAt (i := 0) (n := 0) (by simp)
    (fun _ _ _ => false)).1
  have may : preserved w.base xs → a.release k.1 := by
    intro saved
    have cur := (read.mpr saved).1
    obtain ⟨_,now⟩ := (lifetime run fresh openAt).resolve_right
      (fun bad => by obtain ⟨op,mem,cut⟩ := bad.1; exact saved op mem cut)
    obtain ⟨cell,hit,_⟩ := now.2
    have ticket : k.1.shared.owners.lookup w.base = some t :=
      (show k.1.shared.owners.lookup w.base = a.epoch by rw [← root_eq entry.1];exact cur).trans mine
    have full := exactSize cell hit
    change k.1.shared.objects.lookup (origin w.base) = some cell at hit
    rw [root_eq entry.1] at hit
    exact ⟨cur,⟨entry.1.1,entry.1.2.1,⟨t,mine,ticket⟩,cell,hit,full⟩,clear⟩
  have must : Production.Authority.CanEnd k.1 w → preserved w.base xs := by
    intro ok
    have present : active k.1 a := held ok.1 _ _
    exact read.mp ((active_read present (fun _ _ _ => false)).2 0 0 (by simp))
  exact ⟨binding fit,layoutHere,⟨fun r => must r.2,may⟩,must,fun saved => (may saved).2⟩

-- The pre-state establishes the extent once. There is no independent
-- post-state shape premise, even on a branch that invalidated the view.
theorem fit_after (run : Segment locate q xs k) (fresh : Fresh q.1)
    {a : AccessPath} (start : active q.1 a) : Fits k.1 a := by
  obtain ⟨same,_⟩ := geometry run fresh (older fresh start)
  obtain ⟨_,old,entry,range⟩ := start
  intro v found
  unfold bytes at same
  rw [found,entry] at same
  exact Nat.le_trans range (Nat.le_of_eq (Option.some.inj (same.resolve_left (by simp))).symm)

-- Keep each history paired with its own exit. Two arms with identical
-- final addresses need not have the same origin or control history.
def Reached (e : Branch) (body : List Row) :=
  ∃ (machine : Machine) (lookup : Resolve machine) (start finish : Config machine),
    Segment lookup start body finish ∧ Fresh start.1 ∧ active start.1 e.state.access ∧
    e.state.heap = finish.1

theorem at_join (paths : List (Branch × List Row)) (key : Own.Key) (split)
    (covered : ∀ p ∈ paths, p.1.key = key → Reached p.1 p.2) :
    permitsBranch (paths.map Prod.fst) key split ↔
      (∃ p ∈ paths, p.1.key = key) ∧
      ∀ p ∈ paths, p.1.key = key → preserved p.1.state.access.allocation.base p.2 := by
  have fit : ∀ e ∈ paths.map Prod.fst, e.key = key → Fits e.state.heap e.state.access := by
    intro e mem same
    obtain ⟨p,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,_,_,run,fresh,ok,eq⟩ := covered p inside same
    rw [eq]
    exact fit_after run fresh ok
  constructor
  · intro pass
    obtain ⟨e,mem,same⟩ := pass.1
    obtain ⟨p,inside,rfl⟩ := List.mem_map.mp mem
    refine ⟨⟨p,inside,same⟩,?_⟩
    intro arm member focus
    obtain ⟨_,_,_,_,run,fresh,ok,eq⟩ := covered arm member focus
    have here := ((branch_iff split pass.1 fit).mp pass) _ (List.mem_map_of_mem member) focus
    rw [eq] at here
    exact (captured run fresh ok (i := 0) (n := 0) (by simp) split).1.mp
      ((active_read here split).2 _ _ (by simp))
  · rintro ⟨⟨p,member,same⟩,all⟩
    refine (branch_iff split ⟨p.1,List.mem_map_of_mem member,same⟩ fit).mpr ?_
    intro e mem focus
    obtain ⟨arm,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,_,_,run,fresh,ok,eq⟩ := covered arm inside focus
    rw [eq]
    exact ((lifetime run fresh ok).resolve_right (fun bad => by
      obtain ⟨op,hit,stop⟩ := bad.1
      exact all arm inside focus op hit stop)).2

end Practical.Storage.Trace
