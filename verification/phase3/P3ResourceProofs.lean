import P3Resources

namespace Production.Publication.Resources
open PartC
open ThorShipReads (World Query Trace capture run valid)
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem onResult (w : World) (t : ThorShipReads.Task Tree) (x : String × ThorInput.Bytes) :
    capture w (ThorShipReads.bind t fun xs => .done (x::xs)) =
    (capture w t).map (fun r => (x::r.1,r.2)) := by
  induction t with
  | done | fail => rfl
  | ask q k ih =>
    simp only [ThorShipReads.bind,capture]
    cases w q with
    | none => rfl
    | some v =>
      simp only [Option.bind_some,ih]
      cases capture w (k v) <;> rfl

private theorem checks (w : World) (h : Dependency) (xs : Plan) :
    valid w (journal (h::xs)) =
    (decide (w h.read.1 = some h.read.2) && valid w (journal xs)) := by
  apply Bool.eq_iff_iff.mpr
  simp [journal,valid]

-- Exact successful observations and the converse. Even a stale unused
-- directory entry must not be replaced by a fresh one under the old plan.
theorem fetchExact (w : World) (d : Plan) :
    capture w (fetch d) =
      if valid w (journal d) then some (visible d,journal d) else none := by
  induction d with
  | nil => rfl
  | cons h tail ih =>
    rw [checks]
    cases h with
    | listing dir names =>
      rw [fetch,capture]
      cases answer : w (.listing dir) with
      | none => simp [Dependency.read,answer]
      | some v =>
        cases v <;> try simp [Dependency.read,answer,capture]
        rename_i now
        by_cases same : now = names
        · subst now
          simp only [ih,ite_true]
          cases valid w (journal tail) <;> rfl
        · simp [same,capture]
    | link dest dir name bs =>
      rw [fetch,capture]
      cases answer : w (.file dir name) with
      | none => simp [Dependency.read,answer]
      | some v =>
        cases v <;> try simp [Dependency.read,answer,capture]
        rename_i now
        by_cases same : now = bs
        · subst now
          simp only [onResult,ih,ite_true]
          cases valid w (journal tail) <;> rfl
        · simp [same,capture]

theorem exactPlan {w : World} {l : Lowered} {files log} :
    capture w (assets l) = some (files,log) ↔
      ∃ d, l.dependencies = encode d ∧ valid w (journal d) ∧
        files = visible d ∧ log = journal d := by
  constructor
  · unfold assets
    split
    · exact fun h => by contradiction
    · rename_i ds ok
      rw [fetchExact]
      split
      · rename_i fresh
        intro eq
        cases eq
        exact ⟨ds,(canonical ok).symm,fresh,rfl,rfl⟩
      · exact fun h => by contradiction
  · rintro ⟨d,eq,ok,rfl,rfl⟩
    simp [assets,eq,roundTrip,fetchExact,ok]

theorem materialized {w : World} {l : Lowered} {files} :
    ThorShipReads.run w (assets l) = some files ↔
      ∃ d, l.dependencies = encode d ∧ valid w (journal d) ∧ files = visible d := by
  rw [← ThorShipReads.agreement,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨_,log⟩,ok,rfl⟩
    obtain ⟨d,code,fresh,rfl,_⟩ := exactPlan.mp ok
    exact ⟨d,code,fresh,rfl⟩
  · rintro ⟨d,code,fresh,rfl⟩
    exact ⟨(_,journal d),exactPlan.mpr ⟨d,code,fresh,rfl,rfl⟩,rfl⟩

end Production.Publication.Resources
