import P3MapMachine
import P3SeriesProofs

namespace Production.Standard.Calls.Mapping
open PartC
set_option autoImplicit false

-- This also accounts for repeated equal jobs. A set equality would
-- lose multiplicity and allow an extra invocation of a callback.
theorem partition (r : Resources) (work : Nat → State) (w : Nat) :
    ((assign r work w).caller ++ (assign r work w).remote).Perm ((List.range w).map work) := by
  have comp : ThorParallel.remote r.tasks r.created =
      fun i => !ThorParallel.localRun r.tasks r.created i := by
    funext i
    rw [(ThorParallel.fallback _ _ _).1,Bool.not_not]
  unfold assign
  simp only [comp,← List.map_append]
  exact (List.filter_append_perm _ _).map _

theorem owner (p : Site) (c : Series.Cursor) (req : Int) (r : Resources) (w j : Nat)
    (ok : count (c.input.size / 8) req r = some w) (hj : j < c.input.size / 8) :
    ∃ i, ThorParallel.owns (c.input.size / 8) w i j ∧
      (∀ k, ThorParallel.owns (c.input.size / 8) w k j → k = i) ∧
      ThorParallel.cut (c.input.size / 8) w (i+1) * 8 ≤ c.input.size ∧
      (let f := chunk p c w
       let t := assign r f w
       if ThorParallel.joined r.tasks r.created i then f i ∈ t.remote else f i ∈ t.caller) := by
  obtain ⟨i,hi,uniq,localEq,joinEq⟩ :=
    ThorParallel.schedule _ _ _ _ _ _ _ _ r.tasks r.created ok hj
  refine ⟨i,hi,uniq,?_,?_⟩
  · have := (ThorParallel.in_bounds _ _ _ _ hi).1
    omega
  · dsimp only [assign]
    rw [joinEq]
    split <;> apply List.mem_map.mpr <;> refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi.1,?_⟩,rfl⟩
    · assumption
    · rename_i h
      rw [localEq,Bool.not_eq_true _ |>.mp h]
      rfl

theorem stored {α : Type} (p : Site) (resume : List Step → List Datum → α)
    (c : Series.Cursor) (rest : List Datum) (op : c.op = .pmap)
    (w : Window) (out : c.output = some w) (x y : Series.Word) :
    Series.scan p resume c (.save x) (.number y::rest) =
      some (.store p w (c.index * 8) (Pilot.encode y)
        (resume [.scan p {c with index := c.index+1} .read] rest)) := by
  simp [Series.scan,op,out]

private theorem suspended (fs : Package) (s after : State) (failed : Bool)
    (done : Team) (save : State → Team) (parent : State) :
    advanceLane fs s after failed done save ≠ .advance none none (.parent parent) := by
  unfold advanceLane
  cases single fs s failed with
  | stop result => cases result <;> simp [embed]
  | _ => simp [embed]

-- No early join, even when the last local chunk has already finished.
theorem joined (fs : Package) (after parent : State) (team : Team) (choice : Nat) :
    tick fs after team choice = .advance none none (.parent parent) ↔
      team.caller = [] ∧ team.remote = [] ∧ after = parent := by
  constructor
  · intro h
    unfold tick at h
    dsimp only at h
    split at h
    · exact False.elim (suspended _ _ _ _ _ _ _ h)
    · rename_i out
      split at h
      · rename_i nil
        rw [List.getElem?_eq_none_iff,nil] at out
        simp only [List.isEmpty_nil,ite_true,Nat.add_zero] at out
        have z : team.remote.length = 0 := by
          by_cases pos : 0 < team.remote.length
          · exact False.elim ((Nat.not_le_of_lt (Nat.mod_lt choice pos)) out)
          · omega
        exact ⟨nil,List.length_eq_zero_iff.mp z,by simpa using h⟩
      · exact False.elim (suspended _ _ _ _ _ _ _ h)
  · rintro ⟨a,b,rfl⟩
    simp [tick,a,b]

end Production.Standard.Calls.Mapping
