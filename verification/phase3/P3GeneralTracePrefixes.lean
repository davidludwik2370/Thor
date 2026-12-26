import P3GeneralTraceActivation

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime
set_option autoImplicit false

-- Keep the reference configuration. External input bytes can differ,
-- but a change to the object store, the owner map or control is not
-- a permitted weakening of this invariant.
def Remaining {p : Project Datum} (q : Config p) :=
  ∃ base bs n records a,
    q = Flow.outside (m := p.machine) bs base ∧ linear p n base ∧
    Recorded.collect (paths p) n base = some (records,a)

variable {p : Project Datum} {q t : Config p} {xs : Safety.Trace}

theorem advance {e : Flow.Move p.machine} (rest : Remaining (p := p) q)
    (tried : Flow.Tried p.machine q e) :
    current (row (paths p) q e) ∧ Remaining (p := p) e.after := by
  obtain ⟨base,bs,n,records,a,rfl,det,hit⟩ := rest
  obtain ⟨choice,tried⟩ := tried
  cases n with
  | zero => contradiction
  | succ n =>
    rw [linear,Bool.and_eq_true] at det
    have stable := det.1
    rw [uniqueStep (p := p) (s := (Flow.outside (m := p.machine) bs base).2) stable choice] at tried
    change Flow.first (m := p.machine) (Flow.outside bs base) = .inr e at tried
    rw [Flow.changeStep] at tried
    rw [Recorded.collect] at hit
    cases step : Flow.first (m := p.machine) base with
    | inl stop => rw [step] at tried; contradiction
    | inr move =>
      rw [step] at tried hit det
      cases tried
      obtain ⟨_,good,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨⟨tail,answer⟩,ran,_⟩ := Option.bind_eq_some_iff.mp rest
      simp [guard,failure] at good
      refine ⟨Recorded.authorizedRow (r := row (paths p) _ _) ?_,
        move.after,bs,n,tail,answer,rfl,det.2,ran⟩
      exact good.2

theorem allPrefixes (start : Remaining (p := p) q) (run : Safety.Recorded (labels p) q xs t) :
    Remaining (p := p) t := by
  induction run with
  | nil => exact start
  | cons tried _ _ ih => exact ih (advance start tried).2

theorem proper {pkg fuel receipt} (ran : history pkg fuel = some receipt)
    (det : linear (project pkg) fuel (beginAt pkg)) :
    Safety.Proper (labels (project pkg)) (Flow.Entry (project pkg).machine) := by
  obtain ⟨_,_,trace,_,_,finished,_⟩ := historyOf ran
  have collected := (walked trace).1
  refine ⟨Control.closed (p := project pkg) (fun _ _ => rfl) det finished,?_⟩
  rintro s xs t ⟨args,bs,_,begin⟩ run e tried
  have base : Remaining (p := project pkg) s := by
    change some (Flow.outside (m := (project pkg).machine) bs (beginAt pkg)) = some s at begin
    exact ⟨beginAt pkg,bs,fuel,_,_,(Option.some.inj begin).symm,det,collected⟩
  exact (advance (allPrefixes base run) tried).1

end Production.Standard.General.History.SourcePlace.Calls.Replay
