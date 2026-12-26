import P3CallSteps
import ThorHelperWorkers

/- Runtime mapping. All activations use the existing instruction set,
   so the caller and the workers really do share one evolving heap.
   The scheduler owns the continuation, never the result allocation. -/
namespace Production.Standard.Calls.Mapping
open PartC
open Flow (Instruction)
set_option autoImplicit false

mutual
  def uses : Step → Bool
    | .series _ .pmap | .scan _ _ (.fork _) => true
    | .branch _ x y | .loop _ x y | .again _ x y => inside x || inside y
    | .short _ x | .required _ _ _ x | .candidate _ _ _ _ x | .retained _ x => inside x
    | _ => false
  def inside : List Step → Bool
    | [] => false
    | x::xs => uses x || inside xs
end

def enabled (fs : Package) := fs.any fun f => inside f.2.code

-- Preserve every operation, including the original site and illegal
-- attempted accesses. The scheduler only controls the continuation.
def embed {α β : Type} (k : α → β) : Instruction α → Instruction β
  | .stop result => .stop result
  | .advance p e s => .advance p e (k s)
  | .allocate p a b v f => .allocate p a b v (fun w => k (f w))
  | .load p w i n t f => .load p w i n t (fun v => k (f v))
  | .store p w i v s => .store p w i v (k s)
  | .release p w s => .release p w (k s)
  | .relocate p w a b v f => .relocate p w a b v (fun fresh => k (f fresh))
  | .transfer p w f => .transfer p w (fun fresh => k (f fresh))
  | .indirect p address s => .indirect p address (k s)
  | .opaque p e s => .opaque p e (k s)

-- One local queue, with the caller's range followed by every failed
-- launch in original order. Each successful start runs independently.
structure Team where
  caller : List State
  remote : List State

inductive Mode where
  | parent (s : State)
  | busy (after : State) (lanes : Team)

structure Resources where
  cores : Int
  threads : Bool
  descriptors : Bool
  tasks : Bool
  created : Nat → Bool

-- Any effective processor count and any finite pattern of creation
-- failures can be supplied. A zero choice requests the normal path.
def resources (jobs choice : Nat) : Resources :=
  let mask := choice / (jobs+1)
  ⟨Int.ofNat (jobs - choice % (jobs+1)),!mask.testBit 0,!mask.testBit 1,
    !mask.testBit 2,fun i => !mask.testBit (i+3)⟩

def count (n : Nat) (requested : Int) (r : Resources) :=
  ThorParallel.workers n requested r.cores r.threads false r.descriptors

def chunk (p : Site) (c : Series.Cursor) (workers lane : Nat) : State :=
  let n := c.input.size / 8
  let lo := ThorParallel.cut n workers lane
  let hi := ThorParallel.cut n workers (lane+1)
  -- Only change the logical end of the scan. Keep the original offset
  -- for reads and the full shared output for writes at the absolute index.
  let part := {c with input.size := hi * 8, index := lo}
  ⟨{scopes := [⟨[.scan p part .read],[]⟩], cells := []},[]⟩

def assign (r : Resources) (work : Nat → State) (workers : Nat) : Team :=
  let lanes := List.range workers
  ⟨(lanes.filter (ThorParallel.localRun r.tasks r.created)).map work,
    (lanes.filter (ThorParallel.remote r.tasks r.created)).map work⟩

def launch (s : State) (choice : Nat) : Option (Instruction Mode) := do
  guard (!s.frame.returning)
  let ⟨.scan p c (.fork k)::tail,deferred⟩::outside := s.frame.scopes | none
  let result ← c.output
  let n := c.input.size / 8
  let r := resources n choice
  let workers ← count n k r
  let frame := {s.frame with
    scopes := ⟨tail,deferred⟩::outside,
    stack := .view result::s.frame.stack}
  return .advance p none (.busy ⟨frame,s.saved⟩ (assign r (chunk p c workers) workers))

-- A failed result allocation is observable. A missing descriptor or
-- task table chooses local work instead. Validate the count first.
def single (fs : Package) (s : State) (refused : Bool) : Instruction State :=
  let i := step fs s
  match s.frame.scopes,i with
  | ⟨.series _ .pmap::_,_⟩::_, .allocate p _ _ _ _ =>
    if refused then .stop (.trapped p "pmap: could not allocate the output slice") else i
  | _,_ => i

-- Process an entire activation one instruction at a time. A nested
-- fork executes on that same lane via Series.scan. Returning from an
-- inner callback pops its saved frame before the lane can end.
def advanceLane (fs : Package) (s after : State) (failed : Bool)
    (done : Team) (save : State → Team) : Instruction Mode :=
  match single fs s failed with
  | .stop (.returned _) => .advance none none (.busy after done)
  | op => embed (fun next => .busy after (save next)) op

def tick (fs : Package) (after : State) (team : Team) (choice : Nat) : Instruction Mode :=
  let n := team.remote.length + if team.caller.isEmpty then 0 else 1
  let lane := choice % n
  let failed := choice / n % 2 == 1
  match team.remote[lane]? with
  | some s => advanceLane fs s after failed {team with remote := team.remote.eraseIdx lane}
      (fun next => {team with remote := team.remote.set lane next})
  | none => match team.caller with
    | [] => .advance none none (.parent after)
    | s::rest => advanceLane fs s after failed {team with caller := rest}
        (fun next => {team with caller := next::rest})

def drive (fs : Package) : Mode → Nat → Instruction Mode
  | .parent s,choice =>
    match launch s choice with
    | some op => op
    | none => embed .parent (single fs s (choice % 2 == 1))
  | .busy after team,choice => tick fs after team choice

def machine (fs : Package) : Flow.Machine where
  Control := Mode
  pointerBytes := 8
  positive := by decide
  start i := (enter fs i).map Mode.parent
  next := drive fs

-- An unspecified race between independent outputs is not a requirement
-- that every particular schedule occur on each target. Require any
-- unavoidable outcome, and keep the forward check for *all* executions.
def forced (m : Flow.Machine) (i : Context) (o : Observation) :=
  ∀ q, Flow.enter m i = some q → ∀ other, Flow.Allows m q other → other = o

def runtime (fs : Package) : Flow.Runtime :=
  {run fs with
    machine := if enabled fs then machine fs else Calls.machine fs,
    required := if enabled fs then forced (machine fs) else fun _ _ => True}

theorem serial {fs} (h : enabled fs = false) : runtime fs = run fs := by
  simp [runtime,h,run]

end Production.Standard.Calls.Mapping
