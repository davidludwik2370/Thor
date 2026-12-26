import P3GeneralDelivery

namespace Production.Standard.General.Resolved.Core.Delivery
open PartC Control
set_option autoImplicit false

-- The source graph is finite. After one more pass than the initial
-- number of bodies the result is an actual closed subset, including
-- recursive edges. This argues about all retained exits, not whether a
-- recursive call eventually returns.
theorem closed (slices : Keys) (fuel : Nat) (ds : List Decl)
    (enough : ds.length < fuel) :
    ∃ kept : List Decl, kept.Sublist ds ∧
      solve slices fuel ds = kept.map (·.head.key) ∧
      ∀ d ∈ kept, (inspect ⟨solve slices fuel ds,slices⟩ [] d.body).directReturns := by
  induction fuel generalizing ds with
  | zero => omega
  | succ n ih =>
    let t : Table := ⟨ds.map (·.head.key),slices⟩
    have sub : (keep t ds).Sublist ds := List.filter_sublist
    rw [solve]
    dsimp only
    split
    · rename_i same
      have eq : (keep t ds).length = ds.length := (eq_of_beq same).symm
      exact ⟨ds,List.Sublist.refl _,rfl,List.length_filter_eq_length_iff.mp eq⟩
    · rename_i changed
      have drop : ds.length ≠ (keep t ds).length :=
        fun h => changed (beq_iff_eq.mpr h)
      have lt := sub.length_le
      obtain ⟨kept,part,keys,ok⟩ := ih (keep t ds) (by omega)
      exact ⟨kept,part.trans sub,keys,ok⟩

theorem qualified {ds : List Decl} {slices : Keys} {k : Callee}
    (member : k ∈ solve slices (ds.length + 1) ds) :
    ∃ d ∈ ds, d.head.key = k ∧
      (inspect ⟨solve slices (ds.length + 1) ds,slices⟩ [] d.body).directReturns := by
  obtain ⟨kept,sub,keys,ok⟩ := closed slices (ds.length+1) ds (by omega)
  rw [keys] at member
  obtain ⟨d,atD,rfl⟩ := List.mem_map.mp member
  exact ⟨d,sub.subset atD,rfl,ok d atD⟩

theorem everyArm (left right : Report) :
    (join left right).directReturns ↔ left.directReturns ∧ right.directReturns := by
  simp [join,combine]

theorem everyExit (left right : Report) :
    (sequential left right).directReturns ↔ left.directReturns ∧ right.directReturns := by
  simp [sequential,combine]

theorem boundary (x : Report) :
    ((deliver x).directReturns ∧ (deliver x).escapes = false) ↔
    (x.directReturns ∧ x.value.constructed) ∧
    (x.escapes = false ∧ x.value.scheduled = false) := by
  simp [deliver]

theorem noBorrowUpgrade {t : Table} {key : Callee} (absent : t.creators.contains key = false)
    (args : Report) :
    (call t key args).value.constructed = false ∧
    (call t key args).value.scheduled = args.value.scheduled := by
  simp only [call,absent,Bool.false_eq_true,↓reduceIte]
  split <;> simp [propagate]

-- A charge settled by a common exit must retain any other outstanding
-- debt. An allocation for a different return slot cannot pay it.
theorem preservesDebt (names : Keys) (init body : Report)
    (openDebt : body.value.plain = false) :
    (bindResult names init body).value.plain = false := by
  unfold bindResult
  split
  · split <;> simp [sequential,combine,openDebt]
  · simp [sequential,combine,openDebt]

theorem differentResult {k : Callee} {init body : Report}
    (debt : init.value.plain = false) (other : (body.transfer == .single k) = false) :
    (bindResult [k] init body).value.plain = false := by
  simp [bindResult,other,sequential,combine,debt]

theorem transfers {k : Callee} {init body : Report}
    (fresh : init.value.constructed = true)
    (paid : (body.transfer == .single k) = true)
    (live : body.escapes = false) :
    (bindResult [k] init body).value.plain = body.value.plain ∧
    (bindResult [k] init body).directReturns = init.directReturns := by
  simp [bindResult,paid,live,fresh]

-- Scheduling only changes the lexical context. The exact same header,
-- including a missing release ticket, reaches the storage operations.
theorem unchangedTicket (site : Site) (w : Window) :
    primitive site .scopedOwner [.data (.view w)] = values [.data (.view w)] := by
  rfl

end Production.Standard.General.Resolved.Core.Delivery
