import P3CacheReplies

/- Exact factorization of the three cache fields. This changes the
   proof work, not the external goal, the decoder, or the histories. -/
namespace Production.Extraction.Replay
open PartC Scaffold
set_option autoImplicit false

def OnInputs (p : Parts) (claim : Attempt → Input → Prop) :=
  ∀ a x, demanded (implementation p).allowed (implementation p).source a x → claim a x

def Entries (p : Parts) := Local p.codec.program p.codec.decoder
def Queries (p : Parts) := OnInputs p fun a x =>
  Finishes p.machine a x ∧ Answers p.machine p.codec a x

-- Compare the model from a clean start to the *actual* native computation
-- from the supplied history, never to a transcript chosen by the proof.
def Comparison (p : Parts) := OnInputs p fun a x =>
  renamed (implementation p).odin a.platform
    ((implementation p).fresh (Journal.isolated a x) x)
    (Native.evaluate p.machine Revision.sources a x)

def Observed (p : Parts) := OnInputs p (Accounted p.machine p.codec)

variable {p : Parts}

theorem exactQueries (ok : Entries p) : Observed p ↔ Queries p :=
  ⟨fun h a x need => (localExecution ok).mp (h a x need),
   fun h a x need => (localExecution ok).mpr (h a x need)⟩

theorem noHistory (ok : Entries p) (ran : Observed p) {a x}
    (need : demanded (implementation p).allowed (implementation p).source a x) :
    Native.evaluate p.machine Revision.sources a x =
      coldReads p.cache.plan.program (p.cache.plan.reads a x) := by
  have actualRun : Native.evaluate p.machine Revision.sources a x = p.cache.run a x :=
    same (ran a x need)
  have exactTrace := Journal.agreement p.cache.program p.cache.decoder a 0
    (a.past.foldl Journal.change Journal.empty) (p.cache.requests a x)
    (anyDisk ok _) (adaptive ok a _ _ _)
  rw [adaptiveReplay] at exactTrace
  exact actualRun.trans exactTrace

theorem exactComparison (ok : Entries p) (ran : Observed p) :
    Isolated (implementation p) p.cache.plan ↔ Comparison p := by
  constructor
  · intro h a x need
    rw [noHistory ok ran need]
    exact (h a x need).2.2.2
  · intro h a x need
    exact ⟨rfl,need.1,rfl,by rw [← noHistory ok ran need]; exact h a x need⟩

theorem factor (present : Witness.RequiredInputs p) :
    (Required p ∧ Observed p ∧ Isolated (implementation p) p.cache.plan) ↔
      (Entries p ∧ Queries p ∧ Comparison p) := by
  constructor
  · rintro ⟨provenance,reads,comparison⟩
    have ok := necessary present provenance
    exact ⟨ok,(exactQueries ok).mp reads,(exactComparison ok reads).mp comparison⟩
  · rintro ⟨ok,answers,comparison⟩
    have reads := (exactQueries ok).mpr answers
    exact ⟨sufficient ok,reads,(exactComparison ok reads).mpr comparison⟩

end Production.Extraction.Replay
