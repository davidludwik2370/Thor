import P3Native
import P3Rank
import P3Replay

/- Read the cache protocol from the SAME native computation whose
   terminal observation is used for delivery. A recorded hit cannot
   supply an answer to the replay. The disk and dependency program
   supply that answer, including on a miss. -/
namespace Production.Extraction
open PartC
open ThorInput (Bytes)
open Journal (Disk change choose Script physical)
set_option autoImplicit false

structure Codec where
  program : ThorShipStore.Program Bytes
  decoder : Journal.Decode Bytes

abbrev Node (cpu : Native.Processor) := Option (cpu.State × Native.Record)

def trace (cpu : Native.Processor) : Nat → Node cpu → Script Bytes
  | 0,_ => .endRun .diverged
  | _+1,none => .endRun (.failed "compiler unavailable")
  | n+1,some (q,log) =>
    match cpu.step q with
    | .memo k _ resume => .demand k.writes k.slot k.key k.world
        (fun reply => trace cpu n (some (resume reply,log)))
    | .next event q' => trace cpu n (some (q',Native.observe log event))
    | .exit code out => .endRun (Native.finalize log code out)
    | .fault why => .endRun (.failed why)

noncomputable def requests (cpu : Native.Processor) (a : Attempt) (x : Input) :=
  let m := Native.executable cpu Revision.sources
  let node := m.enter a x
  trace cpu (rank m a node + 1) node

noncomputable def service (cpu : Native.Processor) (c : Codec) : Journal.Service :=
  ⟨Bytes,c.program,c.decoder,requests cpu⟩

def edits (a : Attempt) (i : Nat) (d : Disk) (k : Native.Lookup) :=
  (a.concurrent i ++ k.writes).foldl change d

def reply (c : Codec) (a : Attempt) (i : Nat) (d : Disk) (k : Native.Lookup) :=
  choose c.program c.decoder (edits a i d k) k.slot k.key k.world

-- Finite derivation, one premise per actual lookup. Includes faults
-- and failed builds. Checking the result against the language is a
-- separate obligation. Finiteness here is a conclusion for every
-- demanded invocation, never a requirement of source admission.
inductive Checked (cpu : Native.Processor) (c : Codec) (a : Attempt) :
    Nat → Disk → Node cpu → Prop where
  | missing {i d} : Checked cpu c a i d none
  | exit {q log code out i d} : cpu.step q = .exit code out →
      Checked cpu c a i d (some (q,log))
  | fault {q log why i d} : cpu.step q = .fault why →
      Checked cpu c a i d (some (q,log))
  | step {q log ev q' i d} : cpu.step q = .next ev q' →
      Checked cpu c a i d (some (q',Native.observe log ev)) →
      Checked cpu c a i d (some (q,log))
  | query {q log k r resume i d} : cpu.step q = .memo k r resume →
      r = reply c a i d k →
      Checked cpu c a (i+1) (edits a i d k) (some (resume r,log)) →
      Checked cpu c a i d (some (q,log))

variable {cpu : Native.Processor} {c : Codec} {a : Attempt}

def Accounted (cpu : Native.Processor) (c : Codec) (a : Attempt) (x : Input) :=
  Checked cpu c a 0 (a.past.foldl change Journal.empty)
    ((Native.executable cpu Revision.sources).enter a x)

theorem realizes {i d node} (ok : Checked cpu c a i d node) :
    ∃ n result, Duration (Native.executable cpu Revision.sources) a node n ∧
      Runs (Native.executable cpu Revision.sources) a node result ∧
      physical c.program c.decoder a i d (trace cpu (n+1) node) = result := by
  induction ok with
  | missing => exact ⟨0,_,.stop rfl,.halt rfl,rfl⟩
  | @exit q log code out i d eq =>
    refine ⟨0,Native.finalize log code out,.stop (y := Native.finalize log code out) ?_,.halt ?_,?_⟩
    all_goals simp [Native.executable,trace,eq,physical]
  | @fault q log why i d eq =>
    refine ⟨0,.failed why,.stop (y := .failed why) ?_,.halt ?_,?_⟩
    all_goals simp [Native.executable,trace,eq,physical]
  | step eq _ ih =>
    obtain ⟨n,res,du,run,more⟩ := ih
    refine ⟨n+1,res,.advance ?_ du,.next ?_ run,?_⟩
    · simp [Native.executable,eq]
    · simp [Native.executable,eq]
    · rw [trace,eq]; exact more
  | query eq agree _ ih =>
    obtain ⟨n,res,du,run,more⟩ := ih
    refine ⟨n+1,res,.advance ?_ du,.next ?_ run,?_⟩
    · simp [Native.executable,eq]
    · simp [Native.executable,eq]
    · rw [trace,eq]
      rw [agree] at more
      exact more

theorem same {x} (ok : Accounted cpu c a x) :
    Native.evaluate cpu Revision.sources a x = (service cpu c).run a x := by
  obtain ⟨n,y,du,ran,h⟩ := realizes ok
  have eq : Native.evaluate cpu Revision.sources a x = y := reached ran
  rw [eq]
  change y = physical c.program c.decoder a 0 (a.past.foldl change Journal.empty)
    (requests cpu a x)
  unfold requests
  dsimp only
  rw [rankExact _ _ du,h]

-- A cache branch with a stale recorded answer is inadmissible even if
-- the continuation ignores it and would have printed identical bytes.
theorem requiresReply {i d q log k r resume}
    (step : cpu.step q = .memo k r resume) :
    Checked cpu c a i d (some (q,log)) ↔
      r = reply c a i d k ∧
      Checked cpu c a (i+1) (edits a i d k) (some (resume r,log)) := by
  constructor
  · intro h
    cases h with
    | exit eq | fault eq | step eq _ => rw [step] at eq; contradiction
    | query eq same tail =>
      rw [step] at eq
      cases eq
      exact ⟨same,tail⟩
  · exact fun h => .query step h.1 h.2

theorem stale {i d q k r resume}
    (step : cpu.step q = .memo k r resume) (bad : r ≠ reply c a i d k) (log) :
    ¬Checked cpu c a i d (some (q,log)) :=
  fun h => bad ((requiresReply step).mp h).1

-- Consume a query, an intervening native step and another query.
-- The second read sees the first one's publication and its own edits.
theorem twoReads {q q' k k' resume resume' ev r r' log i d}
    (first : cpu.step q = .memo k r resume)
    (work : cpu.step (resume r) = .next ev q')
    (second : cpu.step q' = .memo k' r' resume')
    (ok : Checked cpu c a i d (some (q,log))) :
    r = reply c a i d k ∧ r' = reply c a (i+1) (edits a i d k) k' := by
  obtain ⟨one,tail⟩ := (requiresReply first).mp ok
  refine ⟨one,?_⟩
  cases tail with
  | exit eq | fault eq | query eq _ _ => rw [work] at eq; contradiction
  | step eq next =>
    rw [work] at eq
    cases eq
    exact ((requiresReply second).mp next).1

theorem noLoop {i d q} (loop : cpu.step q = .next none q) (log) :
    ¬Checked cpu c a i d (some (q,log)) := by
  intro h
  obtain ⟨_,_,du,_⟩ := realizes h
  let m := Native.executable cpu Revision.sources
  have cycle : m.step a (some (q,log)) = .next (some (q,log)) := by
    simp [m,Native.executable,loop,Native.observe]
  have lt := (descendsIff m a cycle).mpr ⟨_,du⟩
  exact Nat.lt_irrefl _ lt

end Production.Extraction
