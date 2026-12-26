import P3GeneralStage

namespace Practical.Stage.HostTrace
open PartC Production Production.Host
open ThorShipReads (World Query)
set_option autoImplicit false

inductive Event where
  | read (q : Query) (v : ThorShipReads.Value)
  | ran (site : Site) (effects : List Effect)

-- Keep the boundaries even for silent computations and repeated reads.
noncomputable def observe (w : World) : Plan → Option (List Event)
  | .ready _ => some []
  | .ask q next => do
      let v ← w q
      return .read q v :: (← observe w (next v))
  | .compute mode site j next => do
      let z ← result j
      let vs ← answer mode z.reason
      return .ran site z.effects :: (← observe w (next vs z.final))
  | _ => none

def emitted : Event → List Effect
  | .ran _ es => es
  | .read .. => []

def fits (w : World) (t : List Event) :=
  ∀ q v, Event.read q v ∈ t → w q = some v

theorem observed {w plan es rt} (ran : Accepted w plan es rt) :
    ∃ t, observe w plan = some t ∧ fits w t ∧ t.flatMap emitted = es := by
  induction ran with
  | ready => exact ⟨[],rfl,by simp [fits],rfl⟩
  | @ask q next v es rt found _ ih =>
    obtain ⟨t,seq,ok,rfl⟩ := ih
    refine ⟨.read q v::t,by simp [observe,found,seq],?_,rfl⟩
    intro x y seen
    rcases List.mem_cons.mp seen with eq | later
    · cases eq; exact found
    · exact ok _ _ later
  | @step j time z mode vs next es rt site used reply _ ih =>
    obtain ⟨t,seq,ok,rfl⟩ := ih
    have stop := finished.mpr ⟨_,used⟩
    refine ⟨.ran site z.effects::t,by simp [observe,stop,reply,seq],?_,rfl⟩
    intro x y seen
    exact ok _ _ ((List.mem_cons.mp seen).resolve_left (by intro h; contradiction))

theorem required {w plan prior code}
    (done : ThorShipReads.run w (schedule prior plan) = some (some (.accepts code))) :
    ∃ t rt, observe w plan = some t ∧ fits w t ∧
      code = Runtime.program rt (prior ++ t.flatMap emitted) := by
  obtain ⟨es,rt,ran,rfl⟩ := Host.trace done
  obtain ⟨t,seen,ok,rfl⟩ := observed ran
  exact ⟨_,_,seen,ok,rfl⟩

theorem coherent {w t q v v'} (ok : fits w t) (seen : .read q v ∈ t)
    (more : .read q v' ∈ t) : v = v' :=
  Option.some.inj ((ok q v seen).symm.trans (ok q v' more))

theorem merge {w t u} (ok : fits w t) :
    fits w (t ++ u) ↔ fits w u := by
  constructor
  · exact fun all q v read => all q v (List.mem_append_right _ read)
  · intro tail q v mem
    exact (List.mem_append.mp mem).elim (ok q v) (tail q v)

theorem changed {w w' t q v} (ok : fits w t) (seen : .read q v ∈ t)
    (different : w q ≠ w' q) : ¬fits w' t :=
  fun later => different ((ok q v seen).trans (later q v seen).symm)

theorem failure {j z mode} (done : result j = some z)
    (bad : answer mode z.reason = none) (site next prior w) :
    ThorShipReads.run w (schedule prior (.compute mode site j next)) =
      some (some (.rejects (jobCause site z.reason) [])) ∧
    (jobCause site z.reason).location = site ∧
    observe w (.compute mode site j next) = none := by
  rw [noRetry done bad]
  exact ⟨rfl,rfl,by simp [observe,done,bad]⟩

theorem origin (site cause : Site) (why : String) (different : cause ≠ site) :
    (jobCause site (.trapped cause why)).related = [cause] := by
  simp [jobCause,different]

end Practical.Stage.HostTrace
