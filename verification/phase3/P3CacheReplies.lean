import P3PacketReplay

/- On a decoder with exact replay, express the native obligation as two
   local properties of the unaltered computation. A memo transition must
   return the independently computed bytes even if its caller ignores
   them. The invocation has to reach a terminal step. -/
namespace Production.Extraction.Replay
open PartC Scaffold
open Journal (Disk)
set_option autoImplicit false

abbrev program (cpu : Native.Processor) := Native.executable cpu Revision.sources

def Answers (cpu : Native.Processor) (c : Codec) (a : Attempt) (x : Input) :=
  ∀ q log key r resume, Reach (program cpu) a x (some (q,log)) →
    cpu.step q = .memo key r resume →
    r = ThorShipReads.run key.world (c.program key.key)

def Finishes (cpu : Native.Processor) (a : Attempt) (x : Input) :=
  ∃ n, Duration (program cpu) a ((program cpu).enter a x) n

variable {cpu : Native.Processor} {c : Codec} {a : Attempt} {x : Input}

theorem ordinary (good : Local c.program c.decoder) (a i d k) :
    reply c a i d k = ThorShipReads.run k.world (c.program k.key) :=
  Journal.chooseEq _ _ _ _ _ _ (anyDisk good _)

theorem follows {node} (checked : Accounted cpu c a x)
    (atNode : Reach (program cpu) a x node) : ∃ i d, Checked cpu c a i d node := by
  induction atNode with
  | initial => exact ⟨0,_,checked⟩
  | advance _ edge previous =>
    obtain ⟨i,d,proof⟩ := previous
    cases proof with
    | missing => contradiction
    | exit hit | fault hit => simp [program,Native.executable,hit] at edge
    | query hit _ more | step hit more =>
      simp only [program,Native.executable,hit] at edge
      cases edge
      exact ⟨_,_,more⟩

theorem actual (good : Local c.program c.decoder) (checked : Accounted cpu c a x) :
    Answers cpu c a x := by
  intro q log k r resume atNode transition
  obtain ⟨i,d,proof⟩ := follows checked atNode
  exact ((requiresReply transition).mp proof).1.trans (ordinary good a i d k)

theorem enough (good : Local c.program c.decoder) (correct : Answers cpu c a x)
    {node n} (endAt : Duration (program cpu) a node n)
    (atNode : Reach (program cpu) a x node) (i : Nat) (d : Disk) : Checked cpu c a i d node := by
  induction endAt generalizing i d with
  | @stop state result last =>
    cases state with
    | none => exact .missing
    | some pair =>
      obtain ⟨q,log⟩ := pair
      cases hit : cpu.step q with
      | exit => exact .exit hit
      | fault => exact .fault hit
      | next | memo => simp [program,Native.executable,hit] at last
  | @advance state next n step _ ih =>
    have tail := ih (Reach.advance atNode step)
    cases state with
    | none => contradiction
    | some pair =>
      obtain ⟨q,log⟩ := pair
      cases hit : cpu.step q with
      | exit | fault => simp [program,Native.executable,hit] at step
      | next e q' =>
        simp only [program,Native.executable,hit] at step
        cases step
        exact .step hit (tail _ _)
      | memo k r resume =>
        simp only [program,Native.executable,hit] at step
        cases step
        exact .query hit ((correct _ _ _ _ _ atNode hit).trans (ordinary good a i d k).symm)
          (tail _ _)

theorem localExecution (good : Local c.program c.decoder) :
    Accounted cpu c a x ↔ Finishes cpu a x ∧ Answers cpu c a x := by
  constructor
  · intro yes
    obtain ⟨n,_,duration,_,_⟩ := realizes yes
    exact ⟨⟨n,duration⟩,actual good yes⟩
  · rintro ⟨⟨n,duration⟩,valid⟩
    exact enough good valid duration .initial _ _

end Production.Extraction.Replay
