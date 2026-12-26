import P3EditProofs

/- Consequences for a source edit followed by a different command.
   The second attempt can use another target and another cache.
   Neither call to the real compiler is assumed to have succeeded. -/
namespace Production.Standard.Editing
open PartC Native Corrections
set_option autoImplicit false

theorem emptyDisk (x : Input) : revised x [] = x := by
  have eq : applyDisk [] x.source = x.source := by
    funext q
    cases q <;> rfl
  simp [revised,eq]

theorem identity (b : Behavior) : Equivalent [] b b := by
  have eq : rebase [] = id := by
    funext o
    cases o with
    | finite _ stop _ => cases stop <;> rfl
    | _ => rfl
  have loc : moved [] = id := by funext site; rfl
  simp [Equivalent,eq,loc]

-- The options, input sources and answer of the editing command are
-- all tied to the same attempt. The next program is the identical
-- project with its requested command and input stream substituted.
structure ApplyAt (book : Book) (a : Attempt) (x : Input) (c : Argv.Command) : Prop where
  fair : Schedule.Fair a.choices
  parsed : Argv.parse x.argv = some c
  allowed : edited x c
  known : ∃ opts before, book a.platform x = some (opts,.valid before)

def sameProject (x : Input) (args : List String) (stdin : ThorInput.Bytes) : Input :=
  {x with argv := args, stdin := stdin}

variable {book : Book} {t : Tools} {a next : Attempt} {x : Input} {c cmd : Argv.Command}
variable {args : List String} {data : ThorInput.Bytes} {opts : Options} {before : Behavior}
variable {plan : Script} {writes : Batch}

structure Applied (t : Tools) (a : Attempt) (x : Input) (writes : Batch) (plan : Script) : Prop where
  first : ∃ y log, Client.Exit t.processor a x (.done y) log 0 ∧
    log.sourceWrites = writes ∧ log.reports = []
  bytes : Explains writes plan
  stable : Stable t a.platform (revised x writes)

-- Choose a single script before quantifying over future commands.
-- A different configuration cannot use a preferable explanation of the bytes.
theorem oneScript (ok : Correct book t) (applyAt : ApplyAt book a x c) :
    ∃ ws plan, Applied t a x ws plan ∧ Across book x c ws plan := by
  obtain ⟨settings,b,src⟩ := applyAt.known
  obtain ⟨y,_,run,_⟩ := ok.valid _ _ _ _ applyAt.fair src
  obtain ⟨log,n,hit⟩ := Client.observed run
  have law := ok.edits _ _ _ _ _ _ _ _ applyAt.fair src applyAt.parsed hit
  obtain ⟨_,_,_,_,⟨rfl,_,_,_,_,quiet⟩,stable⟩ := law.2 applyAt.allowed b rfl
  by_cases none : log.sourceWrites = []
  · rw [none,emptyDisk] at stable
    refine ⟨[],[],⟨⟨y,log,hit,none,quiet⟩,by simp [Explains],by rwa [emptyDisk]⟩,?_⟩
    intro p args data cmd opts before _ _ valid
    exact ⟨before,by rwa [emptyDisk],identity _⟩
  obtain ⟨_,_,_,_,script,_,_,written,across⟩ := law.1 none
  exact ⟨_,_,⟨⟨y,log,hit,rfl,quiet⟩,written,stable⟩,across⟩

theorem nextInput (ok : Correct book t) (applyAt : ApplyAt book a x c)
    (p : Platform) (arg : Argv.parse args = some cmd) (entry : cmd.entry = c.entry)
    (valid : book p (sameProject x args data) = some (opts,.valid before)) :
    ∃ ws plan after, Applied t a x ws plan ∧
      book p (revised (sameProject x args data) ws) = some (opts,.valid after) ∧
      Equivalent plan before after := by
  obtain ⟨ws,s,first,across⟩ := oneScript ok applyAt
  obtain ⟨after,ready,same⟩ := across p args data cmd opts before arg entry valid
  exact ⟨ws,s,after,first,ready,same⟩

-- All permitted startup states and mandatory choices of the old
-- program survive publication. Only source positions may move.
def OriginalExecutable (plan : Script) (t : Tools) (a : Attempt)
    (before : Behavior) (y : Target) (image : Binary) :=
  ∀ args state, let i := Context.start args state
    before.permits i →
    (∃ o, t.processor.execute a.platform image i o) ∧
    (∀ o, t.processor.execute a.platform image i o →
      ∃ old, before.may i old ∧ rebase plan old = backMap y o) ∧
    ∀ old, before.must i old →
      ∃ native, t.processor.execute a.platform image i native ∧ backMap y native = rebase plan old

theorem transportImage {after y image}
    (same : Equivalent plan before after) (compiled : Executable t next after y image) :
    OriginalExecutable plan t next before y image := by
  intro argv state i can
  have yes : after.permits i := by rw [← same.2.1]; exact can
  obtain ⟨progress,may,must⟩ := compiled argv state yes
  have outcomes := same.2.2.2.1 i can
  exact ⟨progress,fun o ran => ((outcomes _).1.mp (may o ran)),
    fun old required => must _ ((outcomes _).2.mpr ⟨old,required,rfl⟩)⟩

theorem buildAfter (ok : Correct book t) (applyAt : ApplyAt book a x c)
    (fair : Schedule.Fair next.choices)
    (req : Client.Request (sameProject x args data) cmd .build) (entry : cmd.entry = c.entry)
    (valid : book next.platform (sameProject x args data) = some (opts,.valid before)) :
    ∃ ws script y log image, Applied t a x ws script ∧
      Client.Exit t.processor next (revised (sameProject x args data) ws) (.done y) log 0 ∧
      log.published = [image] ∧ OriginalExecutable script t next before y image := by
  obtain ⟨ws,s,after,applied,ready,same⟩ :=
    nextInput ok applyAt next.platform req.1 entry valid
  obtain ⟨y,_,log,_,_,_,_,hit,⟨rfl,_,_,_,image,_,pub⟩,_,binaries⟩ :=
    ok.build _ _ _ _ _ fair ready req
  exact ⟨ws,s,y,log,image,applied,hit,pub,
    transportImage same (binaries image (by rw [pub]; simp))⟩

theorem runAfter (ok : Correct book t) (applyAt : ApplyAt book a x c)
    (fair : Schedule.Fair next.choices)
    (req : Client.Request (sameProject x args data) cmd .run) (entry : cmd.entry = c.entry)
    (valid : book next.platform (sameProject x args data) = some (opts,.valid before)) :
    ∃ ws script y log child, Applied t a x ws script ∧
      Client.Exit t.processor next (revised (sameProject x args data) ws) (.done y) log 0 ∧
      log.children = [child] ∧
      Client.Waits t.processor next (revised (sameProject x args data) ws) cmd log child ∧
      OriginalExecutable script t next before y child.image := by
  obtain ⟨ws,s,after,applied,ready,same⟩ :=
    nextInput ok applyAt next.platform req.1 entry valid
  obtain ⟨y,_,log,_,_,_,_,hit,⟨rfl,_,_,image,_,kids⟩,_,binaries⟩ :=
    ok.run _ _ _ _ _ fair ready req
  obtain ⟨child,one⟩ : ∃ child, log.children = [child] := ⟨_,kids⟩
  obtain ⟨exec,wait⟩ := binaries child (by rw [one]; simp)
  exact ⟨ws,s,y,log,child,applied,hit,one,wait,transportImage same exec⟩

-- An edit may delete text, so rebasing can be many-to-one.
-- Pull a report back by existence, without inverting a byte offset.
theorem originalVerdict {after} (same : Equivalent plan before after) (r : Native.Report) (n : Int) :
    Vetting.Sound after.memory r n ↔
      ∃ tr, tr.map (moved plan) = r.trace ∧ Vetting.Sound before.memory {r with trace := tr} n := by
  cases r with
  | mk label tr gaps leaks possible =>
    cases label <;> simp only [Vetting.Sound]
    · constructor
      · rintro ⟨z,rfl,g,s⟩
        exact ⟨[],rfl,z,rfl,g,same.2.2.2.2.1.mpr s⟩
      · rintro ⟨_,rfl,z,rfl,g,s⟩
        exact ⟨z,rfl,g,same.2.2.2.2.1.mp s⟩
    · rw [same.2.2.2.2.2]
      exact ⟨fun ⟨z,h,s,e⟩ => ⟨h,e,z,s⟩,fun ⟨h,e,z,s⟩ => ⟨z,h,s,e⟩⟩
    · constructor
      · rintro ⟨z,rfl,g⟩
        exact ⟨[],rfl,z,rfl,g⟩
      · rintro ⟨_,rfl,z,rfl,g⟩
        exact ⟨z,rfl,g⟩

theorem vetAfter (ok : Correct book t) (applyAt : ApplyAt book a x c)
    (fair : Schedule.Fair next.choices)
    (req : Client.Request (sameProject x args data) cmd .vet) (entry : cmd.entry = c.entry)
    (valid : book next.platform (sameProject x args data) = some (opts,.valid before)) :
    ∃ ws script y log n report, Applied t a x ws script ∧
      Client.Exit t.processor next (revised (sameProject x args data) ws) (.done y) log n ∧
      log.reports = [report] ∧
      (report.verdict = .safe → n = 0 ∧ Vetting.Safe before.memory) ∧
      (report.verdict = .unsafeCode → n = 3 ∧
        ∃ old, Vetting.Failure before.memory old ∧ old.map (moved script) = report.trace) ∧
      (report.verdict = .undetermined → n = 0 ∧ report.gaps > 0) := by
  obtain ⟨ws,s,after,applied,ready,same⟩ :=
    nextInput ok applyAt next.platform req.1 entry valid
  obtain ⟨y,_,log,n,_,_,_,hit,_,_,_,_,report,one,sound,_⟩ :=
    ok.vet _ _ _ _ _ fair ready req
  refine ⟨ws,s,y,log,n,report,applied,hit,one,?_,?_,?_⟩
  all_goals
    intro label
    obtain ⟨tr,loc,prior⟩ := (originalVerdict same report n).mp sound
    simp only [Vetting.Sound,label] at prior
  · exact ⟨prior.1,prior.2.2.2⟩
  · exact ⟨prior.1,tr,prior.2,loc⟩
  · exact ⟨prior.1,prior.2.2⟩

end Production.Standard.Editing
