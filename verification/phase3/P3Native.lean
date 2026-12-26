import P3Revision
import P3Physical
import P3Receipt

/- The observable compiler computation is separate from the five-pass
   model. Reconstruct its result from the sequence of operations. No
   successful artifact, status or list of invocations is an input to
   the reconstruction. Compilation ends at the hand-off to user code.
   A nonzero exit by that code is part of runtime behavior. -/
namespace Production.Native
open PartC
open ThorInput (Bytes)
open ThorShipCall (Call)
set_option autoImplicit false

def buildArgs : List String :=
  ["build","--release","--locked","--offline","--manifest-path","rust/Cargo.toml"]

structure Invocation where
  executable : Bytes
  installation : Revision.SourceTree
  cwd : String
  args : List String
  stdin : Bytes
  input : ThorShipReads.World
  overlays : List ThorFrontDiscovery.Entry
  attempt : Attempt

-- Effects on the ordinary command boundary. The product records the
-- bytes produced by the last native invocation. A publication is an
-- observation of the output at exit. A spawn observes the bytes at exec.
-- A child can run forever. Translation stops at successful handoff.
structure Binary where
  path : String
  contents : Bytes
  deriving DecidableEq

structure Spawn where
  image : Binary
  cwd : String
  argv : List String
  stdin : Bytes
  inheritStdout : Bool
  inheritStderr : Bool
  deriving DecidableEq

inductive Verdict where
  | safe | unsafeCode | undetermined
  deriving DecidableEq

-- Intermediate observations of the current analysis, before output
-- filtering. Extracted from the same run as the report, never chosen
-- by an existential proof after seeing the requested verdict.
inductive Visit where
  | fork                         -- current path replaced by two
  | ended                        -- normal exit or checked trap
  | blocked                      -- unresolved or infeasible candidate
  | violation (trace : List Site) -- reached, before late startup checks
  | invariant                    -- independent complete entry proof
  | budget                       -- queue still nonempty at the path cap
  deriving DecidableEq

inductive Finding where
  | definite | possible | cleanupStop
  deriving DecidableEq

abbrev Reason := String × Option Site

structure Analysis where
  mains : Nat
  preflight : Bool
  visits : List Visit
  startup : Bool
  reasons : List Reason
  cleanup : List Finding
  deriving DecidableEq

-- A projection of the actual report, including the source sites on
-- the printed trace. Counts of leak findings never imply a verdict.
structure Report where
  verdict : Verdict
  trace : List Site
  gaps : Nat
  leaks : Nat
  possibleLeaks : Nat
  cleanupStops : Nat
  -- Visible JSON reasons or the reasons selected for the text renderer.
  shown : List Reason
  analysis : Analysis
  deriving DecidableEq

-- These are events on the translation boundary. A helper run belongs
-- to host, never to the list of invocations on delivered programs.
-- A replacement records the exact contents at the time of a write to
-- user source. Cache history, emitted Odin and user edits are separate.
structure SourceWrite where
  dir : String
  file : String
  prior : Bytes
  updated : Bytes
  deriving DecidableEq

inductive Event where
  | sourceWrite (change : SourceWrite)
  | select (tree : Tree) (settings : List String) (locations : List (Site × Site))
  | invoke (tool : Call)
  | host (effect : Effect)
  | report (n : Notice)
  | linked (image : Binary)
  | published (image : Binary)
  | spawn (child : Spawn)
  | verdict (report : Report)
  | issued -- a runnable program or irrevocable hand-off
  | abandon -- invalidate a prior image before rebuilding
  | internal (message : String)

structure Record where
  selected : Option (Tree × List String × List (Site × Site)) := none
  launches : List (Call × Tree) := []
  host : List Effect := []
  diagnostics : List Notice := []
  vetting : Bool := false
  linking : Bool := false
  product : Option Binary := none
  published : List Binary := []
  children : List Spawn := []
  reports : List Report := []
  sourceWrites : List SourceWrite := []
  issued : Bool := false
  fault : Option String := none

def record (s : Record) : Event → Record
  | .select files flags origins => {s with selected := some (files,flags,origins), linking := false, product := none}
  | .invoke c =>
    match s.selected with
    | none => {s with fault := some "launched without image"}
    | some (files,_,_) => {s with launches := s.launches ++ [(c,files)], linking := true, product := none}
  | .linked binary =>
    {s with linking := false, product := if s.linking then some binary else none
            fault := if s.linking && !s.issued then s.fault else some "unexpected link result"}
  | .published binary =>
    {s with published := s.published ++ [binary], issued := true
            fault := if s.product = some binary then s.fault else some "published different bytes"}
  | .spawn child =>
    {s with children := s.children ++ [child], issued := true
            fault := if s.product = some child.image then s.fault else some "launched different bytes"}
  | .sourceWrite change => {s with sourceWrites := s.sourceWrites ++ [change]}
  | .verdict v => {s with reports := s.reports ++ [v]}
  | .host e => {s with host := s.host ++ [e]}
  | .report n => {s with diagnostics := s.diagnostics ++ [n]}
  | .issued => {s with issued := true}
  | .abandon => {s with selected := none, linking := false, product := none}
  | .internal text => {s with fault := some text}

-- A single reported violation is a completed analysis with status 3.
-- Neither a status alone nor an unsafe report on a different command
-- can authorize an exception. Bind the command from initial argv.
def reportedViolation (s : Record) (status : Int) :=
  status == 3 && s.vetting && !s.launches.isEmpty && !s.issued &&
    s.reports.map Report.verdict == [.unsafeCode]

def answer (s : Record) (status : Int) : Answer Target :=
  match s.fault with
  | some why => .failed why
  | none =>
    if status ≠ 0 ∧ reportedViolation s status = false then
      if s.issued || s.diagnostics.isEmpty then .failed "unexplained failure or delivery on error"
      else .refused s.diagnostics
    else
      match s.selected with
      | none => .failed "no final image"
      | some (files,flags,origins) =>
        .done ⟨files,flags,s.launches.getLast?.map Prod.fst,s.launches,s.host,origins⟩

theorem noDelivery {s status ds} (h : answer s status = .refused ds) :
    s.issued = false ∧ s.fault = none ∧ status ≠ 0 ∧ ds = s.diagnostics ∧ ds ≠ [] := by
  unfold answer at h
  split at h <;> try contradiction
  split at h
  · split at h
    · contradiction
    · cases h; simp_all
  · split at h <;> contradiction

theorem issuePermanent (s : Record) (xs : List Event) :
    (xs.foldl record (record s .issued)).issued = true := by
  suffices aux : ∀ t : Record, t.issued → (xs.foldl record t).issued from aux _ rfl
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro t h
    apply ih
    cases x <;> simp [record,h]
    split <;> rfl

theorem issueThenFail (s : Record) (xs : List Event) (status ds) :
    answer (xs.foldl record (record s .issued)) status ≠ .refused ds :=
  fun bad => Bool.noConfusion ((noDelivery bad).1.symm.trans (issuePermanent s xs))

theorem launchImmutable (s : Record) (c f opts origins replacement flags mapping) :
    let first := record s (.select f opts origins)
    let last := record (record first (.invoke c)) (.select replacement flags mapping)
    last.launches = s.launches ++ [(c,f)] ∧ last.selected = some (replacement,flags,mapping) :=
  ⟨rfl,rfl⟩

-- A returned path is a filesystem observation at exit. A backend
-- invocation has its own snapshot in launches. No target bytes are
-- replaced here, even if a later retry could repair them.
def finalize (s : Record) (status : Int) (out : Option Returned) : Answer Target :=
  match answer s status with
  | .done y =>
    if y.launches.isEmpty then
      if !s.issued && out.any (fun r => r.matches y) then .done y
      else .failed "generation did not deliver selected files"
    else .done y
  | other => other

theorem sealed {s n out y} (h : finalize s n out = .done y) (only : y.launches = []) :
    answer s n = .done y ∧ s.issued = false ∧
    ∃ r, out = some r ∧ r.matches y := by
  cases result : answer s n <;> simp only [finalize,result] at h <;> try contradiction
  rename_i t
  have same : t = y := by
    split at h
    · split at h <;> cases h
      rfl
    · exact Answer.done.inj h
  subst t
  cases out <;> simp [only] at h
  exact ⟨rfl,h.1,_,rfl,h.2⟩

theorem refusal {s n out ds} (ok : finalize s n out = .refused ds) :
    answer s n = .refused ds := by
  cases result : answer s n <;> simp only [finalize,result] at ok <;> try contradiction
  · split at ok
    · split at ok <;> contradiction
    · contradiction
  · exact ok

-- A query includes the preceding publications in this invocation.
-- The processor exposes the actual resolved response (after a miss,
-- recomputation or a hit) and the continuation for any response.
-- Extraction of these instructions from native execution, including
-- completeness of that observation, belongs to the toolchain binding.
structure Lookup where
  writes : List Edit
  slot : String
  key : ThorShipStore.Key
  world : ThorShipReads.World

inductive Instruction (S : Type) where
  | memo (lookup : Lookup) (resolved : Option Bytes) (resume : Option Bytes → S)
  | next (event : Option Event) (state : S)
  | exit (status : Int) (out : Option Returned)
  | fault (why : String)

-- Generic toolchain and machine semantics. The observation map into
-- Event must itself be justified. A trace gathered from one build is
-- not a definition of start or step for the other invocations.
structure Processor where
  State : Type
  build : Platform → Revision.SourceTree → List String → Option Bytes
  start : Invocation → State
  step : State → Instruction State
  -- External processor semantics for actual bytes. The entry context
  -- supplies the initial world. The continuation starts at the exact
  -- transfer state, so it cannot be borrowed from a different run.
  execute : Platform → Binary → Context → Observation → Prop
  resume : State → Spawn → Observation → Option Int → Prop

def initial (files : Revision.SourceTree) (a : Attempt) (x : Input) (binary : Bytes) :
    Invocation := ⟨binary,files,x.cwd,x.argv,x.stdin,x.source,x.overlays,a⟩

def observe (s : Record) : Option Event → Record
  | none => s
  | some op => record s op

def empty (x : Input) : Record := {vetting := x.argv.head? == some "vet"}

def executable (cpu : Processor) (files : Revision.SourceTree) :
    Machine Input Target Unit where
  State := Option (cpu.State × Record)
  enter a x := (cpu.build a.platform files buildArgs).map fun binary =>
    (cpu.start (initial files a x binary),empty x)
  kind _ := ()
  step _ s :=
    match s with
    | none => .halt (.failed "compiler unavailable")
    | some (q,log) =>
      match cpu.step q with
      | .memo _ reply resume => .next (some (resume reply,log))
      | .next ev q' => .next (some (q',observe log ev))
      | .exit code out => .halt (finalize log code out)
      | .fault why => .halt (.failed why)

noncomputable def evaluate (cpu : Processor) (files : Revision.SourceTree) :=
  execute (executable cpu files)

theorem cannotBuild {cpu : Processor} {a files}
    (missing : cpu.build a.platform files buildArgs = none) (x) :
    evaluate cpu files a x = .failed "compiler unavailable" := by
  apply reached
  apply Runs.halt
  simp [executable,missing]

theorem executionRequired {cpu : Processor} {a x t}
    (ok : evaluate cpu Revision.sources a x = .done t) :
    ∃ bin, cpu.build a.platform Revision.sources buildArgs = some bin ∧
    Runs (executable cpu Revision.sources) a
      (some (cpu.start (initial Revision.sources a x bin),empty x)) (.done t) := by
  cases eq : cpu.build a.platform Revision.sources buildArgs with
  | none => rw [cannotBuild eq] at ok; contradiction
  | some bin =>
    refine ⟨bin,rfl,?_⟩
    unfold evaluate execute at ok
    split at ok
    · rename_i found
      have proof := Classical.choose_spec found
      rw [ok] at proof
      simpa only [executable,eq,Option.map_some] using proof
    · contradiction

-- An execution prefix includes all events up to, but excluding, exit.
-- The endpoint must produce the observation on its very next step.
inductive Prefix (cpu : Processor) : cpu.State → Record → cpu.State → Record → Prop where
  | here (q s) : Prefix cpu q s q s
  | query {q s op reply resume last log} : cpu.step q = .memo op reply resume →
      Prefix cpu (resume reply) s last log → Prefix cpu q s last log
  | step {q s op next last log} : cpu.step q = .next op next →
      Prefix cpu next (observe s op) last log → Prefix cpu q s last log

def Ended (cpu : Processor) (q : cpu.State) (s : Record) (y : Target) :=
  ∃ last log n out, Prefix cpu q s last log ∧
    cpu.step last = .exit n out ∧ finalize log n out = .done y

theorem terminal {cpu : Processor} {files a state result}
    (ran : Runs (executable cpu files) a state result) :
    ∀ q s y, state = some (q,s) → result = .done y → Ended cpu q s y := by
  induction ran with
  | @halt here result h =>
    intro q s y initial final
    subst here
    subst result
    change (match cpu.step q with
      | .memo _ reply resume => Move.next (some (resume reply,s))
      | .next op q' => Move.next (some (q',observe s op))
      | .exit code out => .halt (finalize s code out)
      | .fault why => .halt (.failed why)) = .halt _ at h
    cases eq : cpu.step q <;> rw [eq] at h <;> try contradiction
    exact ⟨q,s,_,_,.here q s,eq,Move.halt.inj h⟩
    cases h
  | @next here there result h _ ih =>
    intro q s y initial final
    subst here
    subst result
    change (match cpu.step q with
      | .memo _ reply resume => Move.next (some (resume reply,s))
      | .next op q' => Move.next (some (q',observe s op))
      | .exit code out => .halt (finalize s code out)
      | .fault why => .halt (.failed why)) = .next _ at h
    cases eq : cpu.step q <;> rw [eq] at h <;> try contradiction
    · cases h
      obtain ⟨last,log,n,out,path,exit,done⟩ := ih _ _ _ rfl rfl
      exact ⟨last,log,n,out,.query eq path,exit,done⟩
    cases h
    obtain ⟨last,log,n,out,path,exit,done⟩ := ih _ _ _ rfl rfl
    exact ⟨last,log,n,out,.step eq path,exit,done⟩

def ObservedFiles (cpu : Processor) (a : Attempt) (x : Input) (y : Target) (r : Returned) :=
  ∃ binary last log n,
    cpu.build a.platform Revision.sources buildArgs = some binary ∧
    Prefix cpu (cpu.start (initial Revision.sources a x binary)) (empty x) last log ∧
    cpu.step last = .exit n (some r) ∧ log.issued = false ∧
    answer log n = .done y ∧ r.matches y

theorem observation {cpu a x y} (ok : evaluate cpu Revision.sources a x = .done y)
    (only : y.launches = []) : ∃ r, ObservedFiles cpu a x y r := by
  obtain ⟨bin,built,steps⟩ := executionRequired ok
  obtain ⟨last,log,n,out,path,exit,done⟩ := terminal steps _ _ _ rfl rfl
  obtain ⟨response,noRun,r,rfl,agree⟩ := sealed done only
  exact ⟨r,bin,last,log,n,built,path,exit,noRun,response,agree⟩

end Production.Native
