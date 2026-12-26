import P3CacheInterface
import P3HostTrace

/- Extract memo transitions in their actual order up to a real exit.
   The sequence contains the raw answer, even if the continuation
   discards it. Neither the disk decoder nor the reference language
   participates in the extraction. -/
namespace Production.Extraction.Sequence
open PartC Native
open Journal (Disk)
set_option autoImplicit false

abbrev Event := Lookup × Option ThorInput.Bytes
abbrev Log := List Event

inductive Path (cpu : Processor) : cpu.State → Log → Prop where
  | endRun {q status out} : cpu.step q = .exit status out → Path cpu q []
  | internal {q e next more} : cpu.step q = .next e next →
      Path cpu next more → Path cpu q more
  | query {q k r resume more} : cpu.step q = .memo k r resume →
      Path cpu (resume r) more → Path cpu q ((k,r)::more)

def Issued (cpu : Processor) (a : Attempt) (x : Input) (events : Log) :=
  ∃ binary, cpu.build a.platform Revision.sources buildArgs = some binary ∧
    Path cpu (cpu.start (initial Revision.sources a x binary)) events

variable {cpu : Processor} {a : Attempt} {x : Input} {events : Log}
    {answer : Answer Target} {log : Record} {status : Int}

theorem unique {q es es'} (one : Path cpu q es) (two : Path cpu q es') : es = es' := by
  induction one generalizing es' with
  | endRun stop =>
    cases two with
    | endRun => rfl
    | internal step _ | query step _ => rw [stop] at step; contradiction
  | internal step _ ih | query step _ ih =>
    cases two with
    | endRun stop => rw [step] at stop; contradiction
    | internal move tail | query move tail =>
      rw [step] at move
      cases move
      all_goals rw [ih tail]

theorem determined {other} (h : Issued cpu a x events) (h' : Issued cpu a x other) :
    events = other := by
  obtain ⟨_,built,one⟩ := h
  obtain ⟨_,otherBuilt,two⟩ := h'
  cases Option.some.inj (built.symm.trans otherBuilt)
  exact unique one two

theorem extract {q store last out} (moves : Prefix cpu q store last log)
    (stop : cpu.step last = .exit status out) : ∃ es, Path cpu q es := by
  induction moves with
  | here => exact ⟨_,.endRun stop⟩
  | query step _ ih => obtain ⟨_,more⟩ := ih stop; exact ⟨_,.query step more⟩
  | step step _ ih => obtain ⟨_,more⟩ := ih stop; exact ⟨_,.internal step more⟩

theorem issued (exit : Client.Exit cpu a x answer log status) : ∃ es, Issued cpu a x es := by
  obtain ⟨bin,_,_,built,moves,stop,_⟩ := exit
  obtain ⟨_,path⟩ := extract moves stop
  exact ⟨_,bin,built,path⟩

-- Start from the original history. No clean state assumption and no
-- reordering or batching of edits at distinct memo boundaries.
def Matches (c : Codec) (a : Attempt) : Nat → Disk → Log → Prop
  | _,_,[] => True
  | i,d,(k,r)::more =>
      r = reply c a i d k ∧ Matches c a (i+1) (edits a i d k) more

def ReplayLog (c : Codec) (a : Attempt) (es : Log) :=
  Matches c a 0 (a.past.foldl Journal.change Journal.empty) es

variable {c : Codec}

theorem localSteps {q} (trace : Path cpu q events) (i d s) :
    Checked cpu c a i d (some (q,s)) ↔ Matches c a i d events := by
  induction trace generalizing i d s with
  | endRun exit => exact ⟨fun _ => True.intro,fun _ => .exit exit⟩
  | internal step _ ih =>
    constructor
    · intro h
      cases h with
      | step move more =>
        rw [step] at move
        cases move
        exact (ih _ _ _).mp more
      | exit move | fault move | query move _ _ => rw [step] at move; contradiction
    · exact fun ok => .step step ((ih _ _ _).mpr ok)
  | query move _ ih =>
    rw [requiresReply move,Matches]
    exact and_congr_right fun _ => ih _ _ _

theorem account (trace : Issued cpu a x events) :
    Accounted cpu c a x ↔ ReplayLog c a events := by
  obtain ⟨_,built,path⟩ := trace
  unfold Accounted
  simp only [executable,built,Option.map_some]
  exact localSteps path _ _ _

theorem independent (ok : Replay.Local c.program c.decoder) (i d) :
    Matches c a i d events ↔
      ∀ e ∈ events, e.2 = ThorShipReads.run e.1.world (c.program e.1.key) := by
  induction events generalizing i d with
  | nil => simp [Matches]
  | cons head tail ih =>
    obtain ⟨k,r⟩ := head
    simp only [Matches,Replay.ordinary ok,ih,List.forall_mem_cons]

end Production.Extraction.Sequence
