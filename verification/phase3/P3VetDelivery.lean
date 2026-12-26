import P3Transfer

namespace Production.Standard.VetDelivery
open PartC Native Vetting
set_option autoImplicit false

-- Separate the safety claim on executions from the decision the
-- analysis owes the caller. Neither one establishes the other.
structure Findings (c : Argv.Command) (r : Report) : Prop where
  reasons : r.gaps = r.analysis.reasons.length
  visibility : r.shown = if Replay.details c then r.analysis.reasons else []
  nonempty : ∀ item ∈ r.analysis.reasons, item.1 ≠ ""
  distinct : (r.analysis.reasons.map Replay.reasonKey).Nodup
  leaks : r.leaks = r.analysis.cleanup.count .definite
  possible : r.possibleLeaks = r.analysis.cleanup.count .possible
  stops : r.cleanupStops = r.analysis.cleanup.count .cleanupStop

theorem counted {c r} (ok : Replay.consistent c r) : Findings c r := by
  simp only [Replay.consistent,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,messages⟩,unique⟩,total⟩,shown⟩,definite⟩,possible⟩,stops⟩ := ok
  refine ⟨total,shown,?_,unique,definite,possible,stops⟩
  intro item mem
  have yes := List.all_eq_true.mp messages item mem
  intro empty
  rw [empty] at yes
  contradiction

def Verdict (src : Source) (r : Report) (n : Int) : Prop :=
  match r.verdict with
  | .safe => n = 0 ∧ Safe src ∧ Replay.ready r.analysis ∧
      (Replay.run r.analysis = some .exhausted ∨ Replay.run r.analysis = some .invariant)
  | .unsafeCode => n = 3 ∧ Failure src r.trace ∧ Replay.ready r.analysis ∧
      Replay.run r.analysis = some (.witnessed r.trace)
  | .undetermined => n = 0 ∧ r.gaps > 0 ∧ r.trace = [] ∧
      (Replay.ready r.analysis = false ∨ Replay.run r.analysis = some .unresolved)

theorem required {c r s n} (ok : Replay.consistent c r) (sound : Sound s r n) :
    Verdict s r n := by
  unfold Verdict
  cases h : r.verdict <;> rw [Sound,h] at sound
  · exact ⟨sound.1,sound.2.2.2,Replay.started ok (by rw [h]; decide),Replay.alternatives ok h⟩
  · exact ⟨sound.1,sound.2,Replay.started ok (by rw [h]; decide),Replay.trace ok h⟩
  · exact ⟨sound.1,sound.2.2,sound.2.1,(Replay.uncertain ok).mp h⟩

-- Use the caller's actual terminal observation, including a warm run.
-- No input report, status, successful outcome or replay is a premise.
theorem observed {book t a x opts b c result log n}
    (proof : Correct book t) (fair : Schedule.Fair a.choices)
    (valid : book a.platform x = some (opts,.valid b)) (cmd : Client.Request x c .vet)
    (actual : Client.Exit t.processor a x result log n) :
    ∃ r, log.reports = [r] ∧ Findings c r ∧ Verdict b.memory r n ∧
      (r.verdict = .undetermined ↔
        Replay.ready r.analysis = false ∨ Replay.run r.analysis = some .unresolved) := by
  obtain ⟨_,_,_,_,_,_,_,seen,_,_,_,_,r,issued,sound,_,ok⟩ := proof.vet _ _ _ _ _ fair valid cmd
  obtain ⟨rfl,rfl,_⟩ := Client.unique actual seen
  exact ⟨r,issued,counted ok,required ok sound,Replay.uncertain ok⟩

-- Every reported gap has a nonempty explanation available in detail mode.
theorem explained {c r} (ok : Findings c r) (showAll : Replay.details c)
    (one : 0 < r.gaps) : ∃ item ∈ r.shown, item.1 ≠ "" := by
  rw [ok.reasons] at one
  rw [ok.visibility,showAll]
  obtain ⟨item,mem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos one)
  exact ⟨item,mem,ok.nonempty item mem⟩

end Production.Standard.VetDelivery
