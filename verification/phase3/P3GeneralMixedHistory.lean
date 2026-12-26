import P3GeneralMixedMachine

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

def labels (p : Program) : Safety.Labels (machine p) :=
  ⟨routes p,fun q e => (names p q e).getD []⟩

def fixed : Mode → Bool
  | .choose => false
  | .caller .. => true
  | .active _ st => Control.single st

variable (p : Program)

-- The machine is unbounded. This executable check produces a finite
-- witness only after every choice on the remaining path is fixed.
def walk : Nat → Flow.Config (machine p) → Option Replay.Receipt
  | 0,_ => none
  | n+1,q => do
    guard (fixed q.2)
    match Flow.first (m := machine p) q with
    | .inl result => return ⟨[],⟨[],result,q.1.shared⟩⟩
    | .inr e =>
      let r := row (routes p) q e
      guard (Flow.passes q.1 e.access && Recorded.identified r)
      let ks ← names p q e
      let more ← walk n e.after
      return ⟨(r,ks)::more.events,{more.answer with output := e.out.toList ++ more.answer.output}⟩

def beginAt (code : Plan) : Flow.Config (machine p) :=
  (⟨Literal.initial,1⟩,start code)

structure Observation where
  trace : Replay.Receipt
  outstanding : Pure.Ledger

def attempt (fuel : Nat) (code : Plan) : Option Observation := do
  let q := beginAt p code
  let log ← walk p fuel q
  return ⟨log,← Replay.ledger q.1 [] log.events⟩

def report (fuel : Nat) : Option (List Observation) := do
  guard (!p.plans.isEmpty)
  p.plans.mapM (attempt p fuel)

def review (host : Platform) (req : Production.Origins.Prepared) (fuel : Nat) : Option (List Observation) :=
  (read host req).bind (fun linked => report linked fuel)

variable {p} {q : Flow.Config (machine p)} {n : Nat} {log : Replay.Receipt}

theorem exactHistory (done : walk p n q = some log) :
    Recorded.collect (routes p) n q = some (log.events.map Prod.fst,log.answer) ∧
    ∃ last, Safety.Recorded (labels p) q log.events last ∧
      Flow.first (m := machine p) last = .inl log.answer.result ∧
      last.1.shared = log.answer.shared := by
  induction n generalizing q log with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at done
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp done
    cases hit : Flow.first (m := machine p) q with
    | inl stop =>
      rw [hit] at done
      cases done
      exact ⟨by simp [Recorded.collect,hit],q,.nil _,hit,rfl⟩
    | inr e =>
      rw [hit] at done
      obtain ⟨_,pass,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨ks,bind,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨more,rest,done⟩ := Option.bind_eq_some_iff.mp done
      cases done
      obtain ⟨raw,last,chain,stop,same⟩ := ih rest
      simp [guard,failure] at pass
      refine ⟨?_,last,?_,stop,same⟩
      · simp [Recorded.collect,hit,pass,raw,guard]
        <;> rfl
      · have eq : (labels p).binds q e = ks := by simp [labels,bind]
        rw [← eq]
        exact .cons ⟨0,hit⟩ (Flow.passesIff.mp pass.1) chain

end Production.Standard.General.History.SourcePlace.Calls.Mixed
