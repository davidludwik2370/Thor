import P3GeneralMixedPrefixes

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

variable {p : Program} {n : Nat} {code : Plan} {record : Observation} {rs : List Observation}

theorem accounted (hit : attempt p n code = some record) :
    walk p n (beginAt p code) = some record.trace ∧
    Pure.Tracked (beginAt p code).1 [] record.trace.events record.outstanding := by
  obtain ⟨log,ran,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨debts,paid,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  exact ⟨ran,Replay.tracked paid⟩

theorem everyPlan (hit : report p n = some rs) :
    Covered p ∧ p.plans.length = rs.length ∧
    ∀ j : Nat, p.plans[j]?.bind (attempt p n) = rs[j]? := by
  obtain ⟨_,nonempty,all⟩ := Option.bind_eq_some_iff.mp hit
  have order := Origins.position all
  refine ⟨⟨?_,?_⟩,order⟩
  · intro eq
    simp [guard,failure,eq] at nonempty
  · intro script inside
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp inside
    have bound : i < rs.length := order.1 ▸ (List.getElem?_eq_some_iff.mp found).choose
    have point := order.2 i
    rw [found,List.getElem?_eq_getElem bound] at point
    have got : attempt p n script = some rs[i] := point
    exact ⟨n,_,(accounted got).1⟩

-- A single command heap is retained through all mixed calls. The
-- control and data are those selected from the original prepared input.
-- A clean ledger is separate from both access safety and termination.
theorem fromSource {host req} (hit : review host req n = some rs) :
    ∃ program, read host req = some program ∧
      Safety.Proper (labels program) (Flow.Entry (machine program)) ∧
      program.plans.length = rs.length ∧
      ∀ (i : Nat) (script : Plan) (r : Observation), program.plans[i]? = some script →
        rs[i]? = some r →
        Flow.finish (m := machine program) n (beginAt program script) = some r.trace.answer ∧
        authorized (r.trace.events.map Prod.fst) ∧
        Pure.Tracked (beginAt program script).1 [] r.trace.events r.outstanding ∧
        ∃ last, Safety.Recorded (labels program) (beginAt program script) r.trace.events last ∧
          Flow.first (m := machine program) last = .inl r.trace.answer.result ∧
          last.1.shared = r.trace.answer.shared := by
  obtain ⟨program,front,ran⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨all,len,atIndex⟩ := everyPlan ran
  refine ⟨program,front,proper all,len,?_⟩
  intro i script r row found
  have point := atIndex i
  rw [row,found] at point
  have got : attempt program n script = some r := point
  obtain ⟨walked,paid⟩ := accounted got
  obtain ⟨exactRun,stop⟩ := exactHistory walked
  obtain ⟨finish,current,_⟩ := Recorded.exactTrace exactRun
  exact ⟨finish,current,paid,stop⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed
