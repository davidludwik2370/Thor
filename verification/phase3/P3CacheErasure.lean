import P3CacheTrace

/- The sequence extracted from a terminating monitored run is the unique
   sequence of the unmonitored command. This includes failing source
   checks and every ignored reply. -/
namespace Production.Extraction.Sequence
open PartC Native Standard
open Standard.Provision (Host advance)
set_option autoImplicit false

variable {h : Host} {a : Attempt} {x : Input} {es : Log}
  {s : Provision.System} {cmd : Argv.Command} {o : Options} {decision : Decision}

theorem erase {q : h.processor.State} (p : Path h.processor q es) :
    Path h.direct q.core es := by
  induction p with
  | @endRun q code out exit =>
    change advance (h := h) q.expected (h.step q.core) = .exit code out at exit
    cases raw : h.step q.core <;> rw [raw] at exit <;> simp [advance] at exit
    · split at exit <;> contradiction
    · exact .endRun raw
  | @internal q e next more hit _ ih =>
    change advance (h := h) q.expected (h.step q.core) = .next e next at hit
    cases raw : h.step q.core <;> rw [raw] at hit <;> simp [advance] at hit
    split at hit <;> try contradiction
    obtain ⟨rfl,rfl⟩ := Instruction.next.inj hit
    exact .internal raw ih
  | @query q k r resume more hit _ ih =>
    change advance (h := h) q.expected (h.step q.core) = .memo k r resume at hit
    cases raw : h.step q.core <;> rw [raw] at hit <;> simp [advance] at hit
    · obtain ⟨rfl,rfl,rfl⟩ := hit
      exact .query raw ih
    · split at hit <;> contradiction

theorem direct (p : Issued h.processor a x es) : Issued h.direct a x es := by
  obtain ⟨bin,built,steps⟩ := p
  exact ⟨bin,built,erase (h := h) steps⟩

theorem delivery {t : Tools} {b : Behavior} {post} (given : Delivered t a x b post) :
    ∃ log, Issued t.processor a x log := by
  obtain ⟨_,_,_,_,_,_,_,exit,_⟩ := given
  exact issued exit

theorem obtainLog {t : Tools} (law : Primary.Duty t a x cmd o decision) :
    ∃ log, Issued t.processor a x log := by
  have result := law.1
  cases decision with
  | invalid =>
    obtain ⟨_,_,_,_,_,exit,_⟩ := result
    exact issued exit
  | valid =>
    unfold Primary.outcome at result
    cases act : cmd.action <;> rw [act] at result <;> try contradiction
    all_goals exact delivery result

-- The proof author may reason directly about recorded replies, even
-- without assuming that all decoded entries are well formed. When
-- Entries is available only the fresh computation needs to be checked.
structure Common (h : Host) (a : Attempt) (x : Input) (log : Log) : Prop where
  monitored : Issued h.processor a x log
  original : Issued h.direct a x log
  only : ∀ other, Issued h.direct a x other → log = other
  replay : ∀ c, Accounted h.processor c a x ↔ ReplayLog c a log
  ordinary : ∀ c, Accounted h.direct c a x ↔ ReplayLog c a log
  fresh : ∀ c : Codec, Replay.Local c.program c.decoder →
    (Accounted h.processor c a x ↔
      ∀ e ∈ log, e.2 = ThorShipReads.run e.1.world (c.program e.1.key))

theorem sharing (p : Issued h.processor a x es) : Common h a x es := by
  have raw := direct (h := h) p
  exact ⟨p,raw,fun _ => determined raw,fun _ => account p,fun _ => account raw,
    fun _ ok => (account p).trans (independent ok _ _)⟩

theorem commands (tasks : Primary.Tasks s.tools) (fair : Schedule.Fair a.choices)
    (known : ∀ extra, Reviewed.standard s.tools.equipment extra a.platform x = some (o,decision))
    (request : Client.Request x cmd cmd.action) (mode : Primary.member cmd.action) :
    ∃ log, Common s.native a x log := by
  obtain ⟨_,trace⟩ := obtainLog (Primary.fromTasks tasks a x cmd o decision fair known request mode)
  exact ⟨_,sharing (h := s.native) trace⟩

-- Use any pair of real traces. No requirement that the options, slots,
-- schedules, number of callbacks or history up to these queries agree.
variable {log log' : Log} {c : Codec}

def Fresh (c : Codec) (es : Log) :=
  ∀ e ∈ es, e.2 = ThorShipReads.run e.1.world (c.program e.1.key)

theorem Common.correct (one : Common h a x log) (localCodec : Replay.Local c.program c.decoder)
    (checked : Accounted h.direct c a x) : Fresh c log :=
  (one.fresh c localCodec).mp ((one.replay c).mpr ((one.ordinary c).mp checked))

theorem sameInput {e e' : Event}
    (one : Fresh c log) (two : Fresh c log') (hit : e ∈ log) (hit' : e' ∈ log')
    (key : e.1.key = e'.1.key) (world : e.1.world = e'.1.world) :
    e.2 = e'.2 := by
  rw [one e hit,two e' hit',key,world]

-- On a successful first query, restrict world equality to the *actual*
-- adaptive sequence of reads, even if it contains no positive responses.
theorem relevant {e e' : Event} {payload}
    (one : Fresh c log) (two : Fresh c log') (hit : e ∈ log) (hit' : e' ∈ log')
    (key : e.1.key = e'.1.key) (ok : e.2 = some payload) :
    ∃ rs, ThorShipReads.capture e.1.world (c.program e.1.key) = some (payload,rs) ∧
      (ThorShipReads.valid e'.1.world rs = true →
        e'.2 = e.2 ∧ ThorShipReads.capture e'.1.world (c.program e'.1.key) = some (payload,rs)) := by
  have run := (one e hit).symm.trans ok
  rw [← ThorShipReads.agreement] at run
  obtain ⟨⟨bs,rs⟩,found,eq⟩ := Option.map_eq_some_iff.mp run
  change bs = payload at eq
  subst bs
  refine ⟨rs,found,fun also => ?_⟩
  rw [two e' hit',← key,ok]
  exact ⟨ThorShipReads.usable found also,ThorShipReads.replay found also⟩

end Production.Extraction.Sequence
