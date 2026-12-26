import P3GeneralSourceWorkLoans

/- Use the ordinary control machine for a worker activation. A scheduler
   can interleave the instructions of different calls on the same heap.
   It supplies one activation serial across all of them. -/
namespace Production.Standard.General.Source.Raw.Work
open PartC (Callee Site)
open Resolved.Core Control
set_option autoImplicit false

structure Lane where
  body : Project Item
  current : Term Item
  frames : List (Control.Frame Item) := []

def Lane.next {S : Type} (l : Lane) (serial choice : Nat)
    (save : Lane → Nat → S) (done : List Item → S) : Flow.Instruction S :=
  match l.current,l.frames with
  | .finish (.normal vs),[] => .advance none none (done vs)
  | _,_ =>
    let tick := Control.step l.body.table l.body.encode ⟨l.current,l.frames,serial⟩ choice
    Calls.Mapping.embed (fun t => save ⟨l.body,t.current,t.stack⟩ t.serial) tick

structure Target where
  body : Project Item
  key : Callee
  site : Site

def target {c : Body.Context} (a : Handler c) : Target := ⟨a.project,a.key,a.site⟩

def worker (dest : Target) (x : Item) : Lane :=
  ⟨dest.body,.action (.indirect dest.site dest.key.1 (.call dest.key dest.site [x])),[]⟩

-- The source must determine the callee even on the fallback path.
theorem bodyOf {c : Body.Context} {env t op ty h}
    (ok : resolve c env t op ty = some h) (value : Item) :
    (worker (target h) value).body.table h.key =
      Linking.table (Equations.linked (Body.bodies h.rows)) h.key ∧
    ∃ d, Equations.matching (Body.bodies h.rows) h.key = [d] ∧
      Types.signature c.src c.answers h.key.1 = some d.head := by
  exact ⟨rfl,(callbackSource ok).2.1⟩

-- A completion token is independent of the number of remote lanes.
-- A successful inline launch still yields a token. Missing premises
-- never authorize a return or a fabricated callback outcome.
inductive Program where
  | done
  | gap (p : Site)
  | trap (p : Site) (why : String)
  | localRun (l : Lane) (thenDo : List Item → Program)
  | launch (p : Site) (dest : Target) (batch : Batch) (original : Item)
      (thenDo : Option Nat → Program)
  | dispatch (p : Site) (job : Nat) (dest : Target) (args : List Item) (after : Program)
  | synchronize (p : Site) (job : Nat) (take : Bool) (thenDo : Option Item → Program)

def submit {c : Body.Context} (r : Request c) (context : Project Item)
    (env : Equations.Layout.Activation Item) (k : Option Nat → Program) : Program :=
  .localRun ⟨context,arguments r env,[]⟩ fun vs =>
    match deliver r vs with
    | none => .gap r.site
    | some actual =>
      match prepare r.op r.payload actual.value actual.bounds with
      | none => .gap r.site
      | some (.error msg) => .trap r.site msg
      | some (.ok batch) => .launch r.site (target r.action) batch actual.value k

def sharing (p : Site) (id : Nat) (dest : Target) (b : Batch)
    (k : Option Nat → Program) : Program :=
  let tail := if b.internalWait then
      Program.synchronize p id false (fun _ => k none)
    else k (some id)
  let last := match b.caller with
    | none => tail
    | some x => .localRun (worker dest x) (fun _ => tail)
  .dispatch p id dest b.forks last

structure Team where
  todo : Program
  serial : Nat := 0
  loans : Registry := {}
  -- An old owner cannot be presented again through a shallow alias.
  -- Projecting a new view after a move needs the separate path judgment.
  epochs : List (Nat × Nat) := []
  pending : List (Nat × Option Window) := []
  remote : List (Nat × Lane) := []

def Team.enroll (s : Team) (q : Registry) (receipt : Option Window) (next : Program) :=
  {s with pending := (s.loans.serial,receipt)::s.pending,loans := q,todo := next}

-- This projection only checks conflicts and matching tickets. Live
-- backing and access rights remain obligations of openAt and Flow.
def reserve (s : Team) (m : Workers.Mode) (x : Item) : Option Registry := do
  let w ← Slot.window x
  let key := WorkerFields.number w.base
  if let some t := s.epochs.lookup key then guard (w.owner == some t)
  if let .part _ := m then guard (w.owner.isSome && w.base.offset == 0)
  registerJob s.loans m [⟨key,true,w.owner.isSome⟩] .remote

def enroll (s : Team) (p : Site) (b : Batch) (x : Item) (choice : Nat) (next : Program) :
    Flow.Instruction Team :=
  match reserve s b.mode x with
  | none => .opaque p none s
  | some q =>
    if b.internalWait && !b.forks.isEmpty && choice % 2 == 1 then
      .stop (.trapped p "cannot allocate worker jobs")
    else if b.mode == .move then
      match Slot.window x with
      | some w => .transfer p w (fun loan => s.enroll q (some loan) next)
      | none => .opaque p none s
    else .advance p none (s.enroll q none next)

def pick (s : Team) (i choice : Nat) : Flow.Instruction Team :=
  match s.remote[i]? with
  | none => .opaque ("",0,0) none s
  | some (id,l) =>
    l.next s.serial choice
      (fun a n => {s with remote := s.remote.set i (id,a),serial := n})
      (fun _ => {s with remote := s.remote.eraseIdx i})

def startOne (s : Team) (p : Site) (id : Nat) (l : Lane) (after : Program) :
    Workers.Launch → Flow.Instruction Team
  | .unavailable => .stop (.trapped p "cannot allocate a worker")
  | .inlineHere => .advance p none {s with todo := .localRun l (fun _ => after)}
  | .remote => .advance p none {s with todo := after,remote := s.remote ++ [(id,l)]}

def synchronize (s : Team) (p : Site) (job : Nat) (take : Bool)
    (k : Option Item → Program) (choice : Nat) : Flow.Instruction Team :=
  match s.pending.lookup job with
  | none => .opaque p none s
  | some receipt =>
    if receipt.isSome != take then .opaque p none s
    else if let some i := s.remote.findIdx? (·.1 == job) then pick s i choice
    else
      match finish s.loans job take with
      | none => .opaque p none s
      | some q =>
        let exit := fun x => {s with todo := k x,loans := q,pending := s.pending.filter (·.1 != job)}
        match receipt with
        | none => .advance p none (exit none)
        | some w => .transfer p w fun a =>
          {exit (some (.data (.view a))) with
            epochs := (WorkerFields.number a.base,a.owner.getD 0)::s.epochs}

def stepParent (s : Team) (choice : Nat) : Flow.Instruction Team :=
  match s.todo with
  | .done => if done s.loans && s.pending.isEmpty && s.remote.isEmpty then .stop (.returned [])
             else .opaque ("",0,0) none s
  | .gap p => .opaque p none s
  | .trap p why => .stop (.trapped p why)
  | .localRun l k =>
    l.next s.serial choice (fun a n => {s with todo := .localRun a k,serial := n})
      (fun vs => {s with todo := k vs})
  | .launch p d b x k => enroll s p b x choice (sharing p s.loans.serial d b k)
  | .dispatch p id d xs tail =>
    match xs with
    | [] => .advance none none {s with todo := tail}
    | v::vs =>
      let how := match choice % 3 with
        | 0 => Workers.Launch.remote
        | 1 => .inlineHere
        | _ => .unavailable
      startOne s p id (worker d v) (.dispatch p id d vs tail) how
  | .synchronize p job take k => synchronize s p job take k choice

def step (s : Team) (choice : Nat) : Flow.Instruction Team :=
  let width := s.remote.length+1
  match choice % width with
  | 0 => stepParent s (choice / width)
  | i+1 => pick s i (choice / width)

def machine (program : Program) : Flow.Machine where
  Control := Team
  pointerBytes := 8
  positive := by decide
  start
    | .start .. => some {todo := program}
    | _ => none
  next := step

end Production.Standard.General.Source.Raw.Work
