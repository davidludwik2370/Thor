import P3GeneralSourcePMapRead

namespace Production.Standard.General.Source.Raw.ParallelMap
open PartC (Site Value)
open Control Resolved.Core ThorHelperWorkers
set_option autoImplicit false

-- Processor availability and allocation replies are environmental.
-- The input extent, requested count and result width come from the call.
structure Resources where
  cores : Int
  threads : Bool
  nested : Bool
  result : ThorHelperEffects.Receipt
  work : ThorHelperWorkers.Storage
  tasks : ThorHelperWorkers.Storage
  created : Nat → Bool

def dispatchInput (b : Batch) (io : Resources) : ThorHelperWorkers.Request :=
  ⟨b.count,b.workers,io.cores,io.threads,io.nested,2^63-1,
    b.policy.result.map (fun s => ⟨s.layout.width,io.result⟩),io.work,io.tasks,io.created⟩

def write (b : Batch) (result : Option Window) (j : Nat) (xs : List Item) : Term Item :=
  match b.policy.result,result with
  | none,none => if xs.isEmpty then skip else Resolved.malformed "pmap action returned data"
  | some target,some w =>
    match pack target xs with
    | none => Resolved.malformed "pmap element layout"
    | some raw => .action (.store b.site w (j*target.layout.width) raw skip)
  | _,_ => Resolved.malformed "pmap destination"

def job (b : Batch) (result : Option Window) (j : Nat) : Term Item :=
  let t := b.policy.job.layout
  .action (.load b.site b.jobs (j*t.width) t.width t.native fun raw =>
    match unpack b.policy raw with
    | none => Resolved.malformed "pmap input layout"
    | some args =>
      let f := b.target
      .action (.indirect f.site f.key.1 (.bind (.call f.key f.site args) (write b result j))))

-- Each callback reads its own job when it starts. The next iteration
-- cannot start on that lane until the return has been stored.
def lane (b : Batch) (result : Option Window) (n i : Nat) : Work.Lane :=
  let part := ThorSchedule.indices b.count n i
  ⟨b.target.body,part.foldr (fun j k => Control.sequence (job b result j) k) skip,[]⟩

structure Team where
  caller : List Work.Lane
  remote : List Work.Lane
  result : Option Window

def assign (b : Batch) (io : Resources) (n : Nat) (result : Option Window) : Team :=
  let launched := ThorHelperWorkers.pending (dispatchInput b io) n
  let ids := List.range n
  let part := lane b result n
  ⟨(ids.filter (ThorParallel.localRun launched io.created)).map part,
    (ids.filter (ThorParallel.remote launched io.created)).map part,result⟩

theorem assignedOnce (b : Batch) (io : Resources) {n : Nat}
    (ok : ThorHelperWorkers.dispatch (dispatchInput b io) = some n) {j : Nat} (hj : j < b.count) :
    ∃ i, ThorParallel.owns b.count n i j ∧
      (∀ k, ThorParallel.owns b.count n k j → k = i) ∧
      (ThorParallel.localRun (ThorHelperWorkers.pending (dispatchInput b io) n) io.created i =
        !ThorParallel.remote (ThorHelperWorkers.pending (dispatchInput b io) n) io.created i) := by
  obtain ⟨_,_,workers⟩ := ThorHelperWorkers.accepted ok
  have zero : n = 0 ↔ b.count = 0 := (ThorParallel.count_bounds _ _ _ _ _ _ _ workers).2.2
  obtain ⟨i,owns,unique⟩ := ThorParallel.cover b.count n j (by omega) hj
  exact ⟨i,owns,unique,(ThorParallel.fallback _ _ _).1⟩

-- A completed result is available to the enclosing continuation only
-- after every remote and caller chunk has finished. A worker that could
-- not start is in the caller list, behind chunk zero, in original order.
inductive Stage where
  | operands (l : Work.Lane)
  | launch (xs : List Item)
  | busy (s : Team)
  | joined (xs : List Item)

structure State where
  todo : Stage
  serial : Nat

def start (b : Batch) (io : Resources) (n : Nat) : Flow.Instruction State :=
  if b.workers < 0 then .stop (.trapped b.site "pmap: workers must be nonnegative") else
  match ThorHelperWorkers.dispatch (dispatchInput b io) with
  | none => .stop (.trapped b.site "pmap: could not allocate the output slice")
  | some workers =>
    let join := fun w => State.mk (.busy (assign b io workers w)) n
    match b.policy.result with
    | none => .advance b.site none (join none)
    | some out =>
      if b.count == 0 then .advance b.site none (join (some Grow.nil))
      else .allocate b.site 0 0 ⟨"pmap",List.replicate (b.count*out.layout.width) 0,[]⟩
        (fun w => join (some w))

def tick (s : Team) (serial choice : Nat) : Flow.Instruction State :=
  let width := s.remote.length + if s.caller.isEmpty then 0 else 1
  let i := choice % width
  match s.remote[i]? with
  | some l => l.next serial (choice / width)
      (fun t n => ⟨.busy {s with remote := s.remote.set i t},n⟩)
      (fun _ => ⟨.busy {s with remote := s.remote.eraseIdx i},serial⟩)
  | none =>
    match s.caller with
    | l::tail => l.next serial (choice / width)
        (fun t n => ⟨.busy {s with caller := t::tail},n⟩)
        (fun _ => ⟨.busy {s with caller := tail},serial⟩)
    | [] => .advance none none ⟨.joined (s.result.toList.map (fun w => .data (.view w))),serial⟩

variable {c : Body.Context}

def step (r : ParallelMap.Request c) (io : Resources) (s : State) (choice : Nat) :
    Flow.Instruction State :=
  match s.todo with
  | .operands a => a.next s.serial choice (fun l n => ⟨.operands l,n⟩)
      (fun xs => ⟨.launch xs,s.serial⟩)
  | .launch xs => match deliver r xs with
    | some b => start b io s.serial
    | none => .opaque r.site none s
  | .busy t => tick t s.serial choice
  | .joined _ => .stop (.returned [])

def machine (r : ParallelMap.Request c) (io : Resources) : Flow.Machine where
  Control := State
  pointerBytes := 8
  positive := by decide
  start := fun _ => none
  next := step r io

def Executes (r : ParallelMap.Request c) (io : Resources)
    (env : Equations.Layout.Activation Item) (h : Heap) (n : Nat)
    (effects : List PartC.Effect) (result : List Item) (k : Heap) (last : Nat) :=
  let m := machine r io
  Steps (Flow.motion m) (h,State.mk (.operands (arguments r env)) n)
    effects (k,State.mk (.joined result) last)

end Production.Standard.General.Source.Raw.ParallelMap
