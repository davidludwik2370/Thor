import P3VetDelivery
import P3VetConfigSource

namespace Production.Standard.VetDelivery
open PartC Native Vetting Configuration
set_option autoImplicit false

-- The eligibility condition belongs to this analyzer. It does not
-- limit the supported commands or the language source semantics.
theorem necessary {c r} (ok : Replay.consistent c r)
    (definite : r.verdict ≠ .undetermined) : eligible c := by
  have valid := Replay.started ok definite
  simp only [Replay.ready,Bool.and_eq_true] at valid
  obtain ⟨test,flags⟩ := allowed (Replay.configured ok) valid.1.2
  simpa [eligible,test,List.all_eq_true] using flags

theorem restricted {c r} (ok : Replay.consistent c r)
    (outside : eligible c = false) : r.verdict = .undetermined :=
  Classical.byContradiction fun definite => by
    have accepted := necessary ok definite
    rw [outside] at accepted
    contradiction

theorem details {c r} (ok : Replay.consistent c r)
    (verbose : Replay.details c) : reasons c <+: r.shown := by
  rw [(counted ok).visibility,verbose]
  exact Configuration.first (Replay.configured ok)

-- No need to assume that startup succeeded or an analysis result exists.
-- All configuration reasons must survive in order before other gaps.
theorem unsupported {book t a x opt b c} (correct : Correct book t)
    (fair : Schedule.Fair a.choices) (program : book a.platform x = some (opt,.valid b))
    (cmd : Client.Request x c .vet) (blocked : eligible c = false) :
    ∃ target log r, Client.Exit t.processor a x (.done target) log 0 ∧ log.reports = [r] ∧
      r.verdict = .undetermined ∧ r.trace = [] ∧ 0 < r.gaps ∧
      (reasons c).length ≤ r.gaps ∧
      (Replay.details c → reasons c <+: r.shown) ∧
      (Replay.details c = false → r.shown = []) := by
  obtain ⟨target,_,log,n,_,_,_,exit,_,_,_,_,r,shown,honest,_,ok⟩ :=
    correct.vet _ _ _ _ _ fair program cmd
  have openResult := restricted ok blocked
  rw [Sound,openResult] at honest
  obtain ⟨rfl,none,pos⟩ := honest
  refine ⟨target,log,r,exit,shown,openResult,none,pos,?_,details ok,?_⟩
  · rw [(counted ok).reasons]
    exact (Configuration.first (Replay.configured ok)).length_le
  · intro hidden
    rw [(counted ok).visibility,hidden]
    rfl

end Production.Standard.VetDelivery
