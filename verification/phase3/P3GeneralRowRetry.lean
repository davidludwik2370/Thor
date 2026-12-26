import P3GeneralRowAttempt

/- One row projected from a procedure path. A path enumerated by the
   checker can include a failed append even with spare capacity. Require
   the actual operation and an admitted allocator response at each event.
   No assumptions about the truth of unrelated branch conditions. -/
namespace Production.Standard.General.Resolved.Core.Transfer.Lists
open PartC Contracts Contracts.Rows
set_option autoImplicit false

inductive Sequence (dst : Site) (w : Window) :
    State → List Contracts.Rows.Event → State → Prop
  | nil (s) : Sequence dst w s [] s
  | next {s m k r es b} (allow : Allowed s r)
      (action : attempt s w r = some (b,m)) (tail : Sequence dst w m es k) :
      Sequence dst w s (.append dst b :: es) k

variable {dst : Site} {s k : State} {w : Window} {b : Bool}
  {es : List Contracts.Rows.Event} {response : Option Nat}

theorem transition (loaded : s.valid) (incoming : Incoming s.heap s.outer s.rows w)
    (allow : Allowed s response) (action : attempt s w response = some (b,k)) :
    if b then Accepted s w k else
      k = s ∧ s.rows.length*16 = s.block.bits.length ∧ response = none := by
  by_cases yes : s.need ≤ s.block.bits.length ∨ response.isSome
  · obtain ⟨after,run,good⟩ := proceed loaded incoming allow yes
    rw [run] at action
    cases action
    exact good
  · have full := (required loaded).2.mp (Nat.lt_of_not_le fun le => yes (.inl le))
    cases response with
    | some key => exact False.elim (yes (.inr rfl))
    | none =>
      rw [refused loaded full w] at action
      cases action
      exact ⟨rfl,full,rfl⟩

theorem spare (loaded : s.valid) (room : s.rows.length*16 < s.block.bits.length)
    (incoming : Incoming s.heap s.outer s.rows w) :
    ¬Sequence dst w s (.append dst false :: es) k := by
  intro run
  cases run with
  | next allow action =>
    have full := (transition loaded incoming allow action).2.1
    exact Nat.ne_of_lt room full

theorem projected (loaded : s.valid) (incoming : Incoming s.heap s.outer s.rows w)
    (run : Sequence dst w s es k) (events : pushResult dst es = some b) :
    if b then Accepted s w k else k = s := by
  induction run with
  | nil => simp [pushResult] at events; subst b; rfl
  | @next start mid last r rest hit allow action tail ih =>
    have step := transition loaded incoming allow action
    cases hit with
    | false =>
      have same : mid = start := step.1
      subst mid
      exact ih loaded incoming (by simpa [pushResult,guard] using events)
    | true =>
      cases rest with
      | nil =>
        cases tail
        simp [pushResult,guard] at events
        subst b
        exact step
      | cons => simp [pushResult,guard,failure] at events

-- Link to the body-derived exit. Neither the result flag alone nor a
-- demand can create an event or move the caller's payload.
theorem checkedTransfer {p x d} {dest : Component} (ok : Contracts.Rows.Checked p x d)
    (take : d.clause.kind = .take) (target : d.destination = some dest)
    (list : dest.shape = .list) (loaded : s.valid)
    (incoming : Incoming s.heap s.outer s.rows w)
    (run : Sequence dest.binder w s (x.actions d.input.binder) k) :
    if d.active (Contracts.Rows.outcome x) then Accepted s w k else k = s := by
  apply projected loaded incoming run
  simpa [Contracts.Rows.correct,take,target,moved,list] using ok.agrees

-- Every finite number of refusals is realizable when full. This is
-- for the projection only. A particular body need not issue retries.
theorem retries (loaded : s.valid) (full : s.rows.length*16 = s.block.bits.length)
    (fits : s.need < 2^63) (last : Sequence dst w s es k) (n : Nat) :
    Sequence dst w s (List.replicate n (.append dst false) ++ es) k := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact .next ⟨fits,by simp⟩ (refused loaded full w) ih

theorem table {h block v xs} (loaded : Loaded h (some block) v xs)
    (free : freeOfLoans h.shared block.base) : Table h block xs := by
  refine ⟨⟨loaded.backing.1,free⟩,fun u m => (loaded.owned u m).1,
    List.pairwise_cons.mpr ⟨?_,loaded.unique⟩⟩
  intro u mem overlap
  exact (loaded.owned u mem).2 block rfl ⟨overlap.1.symm,overlap.2.symm⟩

end Production.Standard.General.Resolved.Core.Transfer.Lists
