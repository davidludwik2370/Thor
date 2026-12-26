import P3Imports
import P3Bindings
import P3Send
import ThorJoinEntry

namespace Production.Load
open PartC Physical
open ThorShipReads (Trace World run capture)
open ThorFrontDiscovery (Image Entry)
set_option autoImplicit false

-- Command options are read before the traversal. Imported directories
-- must be discovered, never enumerated by the options decoder.
structure Options where
  root : Request
  tool : String
  flags : List String
  collections : List (String × String)
  help : Bool
  valid : Bool

def request (p : Platform) (x : Input) (opts : Options) : Option ThorShipInput.Request := do
  let cmd::args := x.argv | none
  let action ← ThorJoinPlan.actions.find? fun act => ThorShipPlan.name act == cmd
  guard (ThorJoinEntry.classify cmd args opts.flags opts.help opts.valid ==
    .translate (ThorJoinPlan.route action))
  return ⟨action,p.host,opts.flags,opts.collections,x.overlays⟩

theorem selected {p x o r} (ok : request p x o = some r) :
    x.argv.head? = some (ThorShipPlan.name r.action) ∧ r.overlays = x.overlays ∧
    r.host = p.host ∧ r.flags = o.flags ∧ r.collections = o.collections ∧ o.valid := by
  unfold request at ok
  split at ok
  · rename_i cmd args eq
    simp only [bind,Option.bind_eq_some_iff,guard,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨a,seen,_,k,result⟩ := ok
    split at k
    · rename_i test
      have same := List.find?_some seen
      have act := ThorJoinEntry.required (eq_of_beq test)
      cases result
      exact ⟨by simp [eq,eq_of_beq same],rfl,rfl,rfl,rfl,act.1⟩
    · contradiction
  · contradiction

structure Settings where
  bounds : List (String × Bool)
  auxiliary : Tree

structure Driver where
  -- The validated entry is available without a second observation of the
  -- world. Thor-only flags must not be smuggled through Odin argv.
  options : Platform → Origins.Request → Origins.Prepared → ThorShipReads.Task Options
  settings : List String → ThorShipInput.Request → List Entry → ThorShipReads.Task Settings
  -- Preserve both target selection and the pending edge. A stage label
  -- alone cannot locate a missing transitive import.
  failure : Platform → Input → Locals.Problem → List Notice

structure Session where
  input : Input
  root : Request
  tool : String
  job : ThorShipInput.Request
  config : Image
  library : Imports.Library
  trace : Trace

def rootName : Request → String
  | .package dir _ => dir
  | .single dir name => Origins.key dir name

-- Keep the ordinary driver's option work as an implementation witness.
-- Require it to match the independently determined entry, flags, and
-- ordered collection bindings. Both groups of reads are replayed.
def acceptedOptions (driver : Driver) (p : Platform) (req : Origins.Request) :=
  ThorShipReads.bind (Origins.prepare p req) fun src =>
  ThorShipReads.bind (driver.options p req src) fun opts =>
    if opts.root = src.root ∧ opts.tool = (src.settings p).tool ∧ opts.flags = (src.settings p).flags ∧
        opts.collections = (src.settings p).collections then
      ThorShipReads.Task.done opts
    else .fail

def readOptions (driver : Driver) (p : Platform) (x : Input) : Option Session := do
  let (opts,trace) ← capture (effective x) (acceptedOptions driver p (Origins.request x))
  let req ← request p x opts
  let img ← Imports.setup req
  return ⟨x,opts.root,opts.tool,req,img,Imports.library p opts.root,trace⟩

theorem configured {driver p x s} (ok : readOptions driver p x = some s) :
    s.input = x ∧ s.config.overlay = x.overlays ∧
    x.argv.head? = some (ThorShipPlan.name s.job.action) ∧
    ThorShipReads.valid (effective x) s.trace = true := by
  simp only [readOptions,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨o,tr⟩,opts,r,req,img,cfg,rfl⟩ := ok
  exact ⟨rfl,(Imports.lookup cfg "thor").2.2.trans (selected req).2.1,
    (selected req).1,ThorShipReads.exactReads opts⟩

theorem sameEntry {driver p x s} (ok : readOptions driver p x = some s) :
    ∃ src, run (effective x) (Origins.prepare p (Origins.request x)) = some src ∧
      s.root = src.root ∧ s.tool = (src.settings p).tool ∧ s.job.flags = src.command.flagsForSelection ∧
      s.job.collections = (src.settings p).collections ∧
      run (effective x) (files s.root) = some src.entries := by
  simp only [readOptions,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨o,tr⟩,opts,r,req,img,_,rfl⟩ := ok
  have actual := congrArg (Option.map Prod.fst) opts
  rw [ThorShipReads.agreement] at actual
  simp only [acceptedOptions,ThorShipReads.chain,Option.bind_eq_some_iff,Option.map_some] at actual
  obtain ⟨src,taken,attempt,_,passed⟩ := actual
  split at passed
  · rename_i same
    change some attempt = some o at passed
    cases passed
    obtain ⟨root,tool,flags,collections⟩ := same
    have selected' := (selected req).2.2.2
    exact ⟨src,taken,root,tool,selected'.1.trans flags,selected'.2.1.trans collections,
      root.symm ▸ (Origins.prepared taken).2.2.2.2.1⟩
  · contradiction

structure Queue where
  session : Session
  walk : Walk
  fileTrace : Trace

def enqueue (s : Session) : Queue := ⟨s,initial s.root,[]⟩

def expand (q : Queue) : Option Queue := do
  let (next,events) ← capture (effective q.session.input)
    (advance (Imports.queue q.session.library q.session.config) q.walk)
  return ⟨q.session,next,q.fileTrace ++ events⟩

def Complete (q : Queue) :=
  Walked (effective q.session.input) (Imports.queue q.session.library q.session.config) q.session.root q.walk ∧
    ThorShipReads.valid (effective q.session.input) q.fileTrace = true

theorem begins (s) : Complete (enqueue s) := ⟨.start,rfl⟩

theorem nextQueue {q q'} (exist : q.walk.pending ≠ []) (prev : Complete q)
    (ok : expand q = some q') :
    q'.session = q.session ∧ Complete q' := by
  simp only [expand,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨n,events⟩,runStep,rfl⟩ := ok
  refine ⟨rfl,.more prev.1 exist ?_,?_⟩
  · rw [← ThorShipReads.agreement,runStep]; rfl
  · have observed := ThorShipReads.exactReads runStep
    simpa only [ThorShipReads.valid,List.all_append,Bool.and_eq_true] using And.intro prev.2 observed

-- Retain the invocation directory separately from every argument. An
-- absolute entry can select the same files from two different directories,
-- while a relative collection or output still resolves against the caller.
def invocation (x : Input) := x.cwd :: x.argv

def assemble (p : Platform) (q : Queue) (settings : Settings) (events : Trace) : Snapshot :=
  ⟨{q.session.config with disk := q.walk.sources},rootName q.session.root,
   invocation q.session.input,q.session.trace ++ q.fileTrace ++ events,
   settings.bounds,p.sdk,settings.auxiliary⟩

inductive State where
  | options (x : Input)
  | directory (q : Queue)
  | resources (q : Queue)
  | prepared (q : Queue) (settings : Settings) (observed : Trace)

def step (d : Driver) (a : Attempt) : State → Move State Snapshot
  | .options x =>
    match readOptions d a.platform x with
    | some s => .next (.directory (enqueue s))
    | none => .halt (.refused (d.failure a.platform x .options))
  | .directory q =>
    if q.walk.pending = [] then .next (.resources q)
    else match expand q with
      | some n => .next (.directory n)
      | none => .halt (.refused (d.failure a.platform q.session.input (.incomplete q.walk)))
  | .resources q =>
    match capture (effective q.session.input) (d.settings q.session.input.argv q.session.job q.walk.sources) with
    | some (s,r) => .next (.prepared q s r)
    | none => .halt (.refused (d.failure a.platform q.session.input (.incomplete q.walk)))
  | .prepared q s r => .halt (.done (assemble a.platform q s r))

def loader (d : Driver) : Machine Input Snapshot Selection where
  State := State
  enter _ := .options
  step := step d
  kind
    | .options _ => .replies
    | .directory _ => .files
    | .resources _ => .toolchain
    | .prepared .. => .assemble

def Ready (d : Driver) (p : Platform) (x : Input) (q : Queue) :=
  readOptions d p x = some q.session ∧ Complete q

def readSettings (d : Driver) (q : Queue) := capture (effective q.session.input)
  (d.settings q.session.input.argv q.session.job q.walk.sources)

def authentic (d : Driver) (p : Platform) (x : Input) : State → Prop
  | .options y => y = x
  | .directory q => Ready d p x q
  | .resources q => Ready d p x q ∧ q.walk.pending = []
  | .prepared q s r => Ready d p x q ∧ q.walk.pending = [] ∧ readSettings d q = some (s,r)

theorem transition {d a x i j} (h : authentic d a.platform x i)
    (moved : step d a i = .next j) : authentic d a.platform x j := by
  cases i with
  | options y =>
    change y = x at h
    subst y
    simp only [step] at moved
    split at moved
    · rename_i eq
      cases moved; exact ⟨eq,begins _⟩
    · contradiction
  | directory q =>
    change Ready d a.platform x q at h
    simp only [step] at moved
    split at moved
    · rename_i eq
      cases moved; exact ⟨h,eq⟩
    · rename_i more
      split at moved
      · rename_i eq
        obtain ⟨same,checked⟩ := nextQueue more h.2 eq
        cases moved; exact ⟨h.1.trans (congrArg some same.symm),checked⟩
      · contradiction
  | resources q =>
    simp only [step] at moved
    split at moved
    · rename_i eq
      cases moved; exact ⟨h.1,h.2,eq⟩
    · contradiction
  | prepared => contradiction

end Production.Load

namespace Production.Load
open PartC Physical
open ThorShipReads (World run)
open ThorFrontDiscovery (Entry)
set_option autoImplicit false

def observed (w : World) (e : Entry) := w (.file e.dir e.name) = some (.data e.raw)

theorem cameFrom {w req es} (ok : run w (files req) = some es) :
    ∀ e ∈ es, observed w e := by
  cases req with
  | single dir name =>
    rw [files,ThorShipReads.chain,Option.bind_eq_some_iff] at ok
    obtain ⟨e,loaded,done⟩ := ok
    obtain ⟨sameD,sameN,raw⟩ := ThorShipInput.bytes.mp loaded
    simp only [run,Option.some.injEq] at done
    subst es
    simp [observed,sameD,sameN,raw]
  | package =>
    obtain ⟨dir,names,_,_,_,found⟩ := exactPackage ok
    intro e mem
    obtain ⟨same,_,data⟩ := (found e).mp mem
    unfold observed; rwa [same]

theorem eachRead {w imports root q} (h : Walked w imports root q) :
    ∀ e ∈ q.sources, observed w e := by
  induction h with
  | start => simp [initial]
  | @more a b _ todo next ih =>
    cases eq : a.pending with
    | nil => contradiction
    | cons q qs =>
      by_cases seen : q ∈ a.visited
      · simp [advance,eq,seen,run] at next
        subst b; exact ih
      simp only [advance,eq,seen,↓reduceIte,ThorShipReads.chain,Option.bind_eq_some_iff] at next
      obtain ⟨entries,loaded,done⟩ := next
      split at done
      · contradiction
      · simp only [run,Option.some.injEq] at done
        subst b
        intro f mem
        rcases List.mem_append.mp mem with earlier | batch
        · exact ih f earlier
        · exact cameFrom loaded f (List.mem_filter.mp batch).1

def Captured (driver : Driver) (p : Platform) (x : Input) (s : Snapshot) :=
  ∃ q settings events, Ready driver p x q ∧ q.walk.pending = [] ∧
    readSettings driver q = some (settings,events) ∧ s = assemble p q settings events

theorem history {d a s} {i : (loader d).State} (ran : Runs (loader d) a i (.done s)) :
    ∀ x, authentic d a.platform x i → Captured d a.platform x s := by
  generalize result : Answer.done s = out at ran
  induction ran with
  | @halt i y eq =>
    subst y
    intro x h
    change State at i
    change step d a i = .halt (.done s) at eq
    cases i with
    | prepared q settings trace =>
      simp only [step,Move.halt.injEq,Answer.done.injEq] at eq
      exact ⟨q,settings,trace,h.1,h.2.1,h.2.2,eq.symm⟩
    | _ =>
      simp only [step] at eq
      repeat first | split at eq | cases eq
  | next eq _ ih => exact fun x h => ih result x (transition h eq)

theorem collected {d a x s} (ok : execute (loader d) a x = .done s) :
    Captured d a.platform x s ∧ s.image.overlay = x.overlays ∧
    s.flags = invocation x ∧ s.sdk = a.platform.sdk ∧
    ThorShipReads.valid (effective x) s.observations = true ∧
    ∀ e ∈ s.image.disk, observed (effective x) e := by
  have saved := history (Delivery.ran ok) x rfl
  refine ⟨saved,?_⟩
  obtain ⟨q,settings,trace,⟨config,seen⟩,_,aux,rfl⟩ := saved
  obtain ⟨same,overlay,_,options⟩ := configured config
  have read := ThorShipReads.exactReads aux
  obtain ⟨walked,events⟩ := seen
  rw [same] at walked events read
  refine ⟨overlay,congrArg invocation same,rfl,?_,eachRead walked⟩
  simpa only [assemble,ThorShipReads.valid,List.all_append,Bool.and_eq_true] using
    And.intro (And.intro options events) read

theorem changedRead {d a x s q v} (ok : execute (loader d) a x = .done s)
    (member : (q,v) ∈ s.observations) {later}
    (changed : effective later q ≠ effective x q) :
    ThorShipReads.valid (effective later) s.observations = false := by
  have real := ThorShipReads.observed.mp (collected ok).2.2.2.2.1 q v member
  rw [real] at changed
  exact ThorShipReads.invalid member changed

end Production.Load

namespace Production.Load
open PartC Physical ThorFrontDiscovery
set_option autoImplicit false

theorem overridden {e : Entry} {es} (unique : (es.map Entry.key).Nodup) (contains : e ∈ es) :
    overrideAt es e.dir e.name = some e.raw := by
  induction es with
  | nil => contradiction
  | cons a es ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    obtain rfl|mem := List.mem_cons.mp contains
    · simp [overrideAt,Entry.key]
    have conflict : e.key ≠ a.key := fun k => unique.1 (k ▸ List.mem_map_of_mem mem)
    have nope : ((e.dir,e.name) == a.key) = false := beq_eq_false_iff_ne.mpr conflict
    simpa [overrideAt,List.lookup,nope] using ih unique.2 mem

theorem allFiles {d a x s} (ok : execute (loader d) a x = .done s)
    (valid : ThorFrontDiscovery.valid s.image = true) :
    s.image.overlay = x.overlays ∧ ∀ f ∈ ThorFrontDiscovery.files s.image,
      effective x (.file f.dir f.name) = some (.data f.raw) := by
  obtain ⟨_,same,_,_,_,actual⟩ := collected ok
  refine ⟨same,fun f mem => ?_⟩
  rcases List.mem_append.mp mem with replaced|disk
  · apply shadows
    rw [← same]
    have nd : (s.image.overlay.map Entry.key).Nodup := by
      simp [ThorFrontDiscovery.valid] at valid; exact valid.1.2
    exact overridden nd replaced
  · exact actual f (List.mem_filter.mp disk).1

end Production.Load
