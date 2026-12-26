import P3GeneralOwnerFate
import P3GeneralSafety

namespace Production.Standard.General.Pure.Settlement
open PartC History
set_option autoImplicit false

variable {entry : Heap} {before final : Ledger} {trace : Origins.Log} {returns : Ref → Prop}

theorem outstanding (run : Tracked entry before trace final)
    (covered : ∀ d ∈ final, returns d.generation) :
    ∀ d ∈ before, Fate returns d.generation (trace.map Prod.fst) := by
  induction run with
  | done => exact fun d mem => .result (covered d mem)
  | more change _ ih => exact fun _ owed => follows change owed (ih covered)

variable {n : Nat} {r : Row} {names : Origins.Names} {tail : Origins.Log} {site : Site} {w : Window}

theorem named (run : Tracked entry before trace final)
    (covered : ∀ d ∈ final, returns d.generation)
    (atStep : trace.drop n = (r,names)::tail) (bound : (site,w) ∈ names) :
    Fate returns (Production.origin w.base) (tail.map Prod.fst) := by
  induction n generalizing trace before with
  | zero =>
    rw [List.drop_zero] at atStep
    subst trace
    cases run with
    | more op later => exact outstanding later covered _ (newName op bound)
  | succ n ih =>
    cases run with
    | done => simp at atStep
    | more _ later => exact ih later (by simpa using atStep)

-- The exit permission is structural reachability through actual return
-- values, not a free choice of an output owner in the proof.
theorem functionExit {m : Flow.Machine} {l : Safety.Labels m} {q last values out}
    (ok : Safety.correct l q last trace values out)
    (atStep : trace.drop n = (r,names)::tail) (bound : (site,w) ∈ names) :
    Fate (fun ref => ∃ p a, Safety.At last.1 values p a ∧ Production.origin a = ref)
      (Production.origin w.base) (tail.map Prod.fst) := by
  obtain ⟨_,run,covered⟩ := Safety.debtReturned ok
  exact named run covered atStep bound

-- The checked caller returns no owners. Each named allocation and
-- receiver must therefore reach an actual release, possibly after
-- several relocations. The same release may pay several aliases.
theorem noOutput {scripts e steps code receipt}
    (ok : Origins.checkOne scripts e steps code = some receipt)
    (atStep : receipt.events.drop n = (r,names)::tail) (bound : (site,w) ∈ names) :
    Fate (fun _ => False) (Production.origin w.base) (tail.map Prod.fst) :=
  named (Origins.oneHistory ok).2.2.1 (by simp) atStep bound

theorem eventually {ref xs} (paid : Fate (fun _ => False) ref xs) :
    ∃ step ∈ xs, ∃ w, step.op = some (.release w) := by
  induction paid with
  | result no => contradiction
  | freed op _ => exact ⟨_,.head _,_,op⟩
  | later _ _ ih | moved _ _ _ _ _ _ ih =>
    obtain ⟨x,mem,rest⟩ := ih
    exact ⟨x,.tail _ mem,rest⟩

end Production.Standard.General.Pure.Settlement
