import P3GeneralMixedFacts

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

variable {s t : Suspended} {k : Site} {xs : List Caller.Use} {v : Datum} {charge : Safety.BindingEvent}

-- Publication does not allocate. A moved result retains the ticket
-- that the callee returned. The named charge is attached to the
-- caller's new local, including when that value is later moved again.
theorem received (dest : s.pending = some (.owner k))
    (ok : publish s [v] = some (t,charge)) :
    ∃ a, location v = some a ∧ a.epoch.isSome ∧ a.epoch = a.allocation.owner ∧
      t.pending = none ∧ t.views = s.views ∧ t.cursor = s.cursor.bind k a.allocation ∧
      charge = [(k,a.allocation)] ∧
      referent t.cursor t.views k [] = some (Origins.direct k a.allocation []) := by
  unfold publish at ok
  rw [dest] at ok
  obtain ⟨a,loc,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,allow,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  have selected : ((s.cursor.cells.lookup k).isNone && (s.views.lookup k).isNone &&
      a.epoch.isSome && a.epoch == a.allocation.owner) := by simpa [guard,failure,and_assoc] using allow
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at selected
  obtain ⟨⟨⟨_,empty⟩,tick⟩,ticket⟩ := selected
  refine ⟨a,loc,tick,ticket,rfl,rfl,rfl,rfl,?_⟩
  simp [guard,referent,Caller.Cursor.bind,empty,← ticket,tick]

theorem projectedFrom (dest : s.pending = some (.view k xs))
    (ok : publish s [v] = some (t,charge)) :
    ∃ x ∈ xs, ∃ a y, referent s.cursor s.views x.key [] = some a ∧ location v = some y ∧
      y.descends a.localSlot ∧ a.epoch = y.epoch ∧
      (∃ i n wr, a.allocation.project i n wr = some y.allocation) ∧
      y.allocation.owner = none ∧ y.epoch.isSome ∧ charge = [] ∧ t.pending = none ∧
      t.cursor = s.cursor.bind k y.allocation ∧ t.views = (k,.result y)::s.views ∧
      ∀ suffix, referent t.cursor t.views k suffix =
        some ⟨Origins.localAt k,y.path ++ suffix,y.allocation,y.epoch,y.localSlot::y.lineage⟩ := by
  unfold publish at ok
  rw [dest] at ok
  obtain ⟨y,loc,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨paths,seen,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,allow,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  have checks : ((s.cursor.cells.lookup k).isNone && (s.views.lookup k).isNone &&
      y.allocation.owner.isNone && y.epoch.isSome && paths.any fun z => Replay.fromInput z y) := by
    simpa [guard,failure,and_assoc] using allow
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at checks
  obtain ⟨⟨⟨_,free⟩,ticket⟩,fromParent⟩ := checks
  obtain ⟨a,mem,correct⟩ := List.any_eq_true.mp fromParent
  obtain ⟨i,atPath⟩ := List.mem_iff_getElem?.mp mem
  have exactPos := (Origins.position seen).2 i
  rw [atPath] at exactPos
  obtain ⟨x,found,parent⟩ := Option.bind_eq_some_iff.mp exactPos
  obtain ⟨under,same,projected⟩ := Replay.subregion correct
  refine ⟨x,List.mem_of_getElem? found,a,y,parent,loc,under,same,projected,free,ticket,rfl,rfl,rfl,rfl,?_⟩
  intro suffix
  simp [guard,referent,Caller.Cursor.bind,free,ticket]

theorem noResurrection {a key suffix y}
    (saved : s.views.lookup key = some (.result y))
    (used : referent s.cursor s.views key suffix = some a)
    {epoch} (ticket : y.epoch = some epoch) (h) :
    ¬a.current (Flow.reissue h (Production.origin y.allocation.base) epoch) := by
  obtain ⟨_,_,_,_,_,_,live⟩ := returnedPath saved used
  exact fun now => Lifetime.expired (old := y) rfl ticket h ((live _).mp now)

end Production.Standard.General.History.SourcePlace.Calls.Mixed
