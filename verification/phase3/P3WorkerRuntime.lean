import P3WorkerSyntax
import P3MapMachine

/- Single-owner worker programs. A remote callback and caller share the
   same heap. Creation failure puts the *same* lane on the caller. The
   user still owes completion. No precomputed result or worker output
   can stand in for the array accesses. -/
namespace Production.Standard.Workers
open PartC Flow
set_option autoImplicit false

structure Lane where
  id : Nat
  action : Callback
  data : Window
  pos : Nat := 0
  pending : Option (BitVec 64) := none
  called : Bool := false

inductive Work where
  | command (op : Op)
  | launch (site : Site) (job : Nat) (fn : Callback) (span : Span) (localOnly : Bool)
  | inlineWork (lane : Lane)
  | output (word : BitVec 64)

structure State where
  todo : List Work
  owner : Window
  remote : List Lane := []

inductive Stage where
  | setup
  | active (s : State)

def again (s : State) (ws : List Work) := Stage.active {s with todo := ws ++ s.todo}

def laneStep (l : Lane) (done : Stage) (save : Lane → Stage) : Instruction Stage :=
  if !l.called then .indirect l.action.entry (some l.action.entry) (save {l with called := true})
  else if l.pos * 8 >= l.data.size then .advance none none done
  else
    let next := {l with pos := l.pos+1, pending := none}
    match l.pending with
    | some n => .store l.action.element l.data (l.pos*8) (Pilot.encode (n+1)) (save next)
    | none => .load l.action.element l.data (l.pos*8) 8 "int" fun v =>
      if l.action.effect == .inspect then save next
      else save {l with pending := some (Pilot.decode v)}

def pick (s : State) (i : Nat) : Instruction Stage :=
  match s.remote[i]? with
  | some l => laneStep l (.active {s with remote := s.remote.eraseIdx i})
      fun next => .active {s with remote := s.remote.set i next}
  | none => .opaque ("",0,0) none (.active s)

def start (s : State) (p : Site) (key : Nat) (fn : Callback) (r : Span) (how : Launch) :
    Instruction Stage :=
  let access := fn.effect == .increment
  match s.owner.project (r.lo*8) ((r.hi-r.lo)*8) access with
  | none => .opaque ("",0,0) none (.active s)
  | some w =>
    let l : Lane := {id := key,action := fn,data := w}
    match how with
    | .unavailable => .stop (.trapped p "cannot allocate a worker")
    | .inlineHere => .advance p none (again s [.inlineWork l])
    | .remote => .advance p none (.active {s with remote := s.remote ++ [l]})

def submit (s : State) (p : Site) (k : Nat) (how : Call) (cb : Callback) (choice : Nat) :
    Instruction Stage :=
  let n := s.owner.size / 8
  let all := Work.launch p k cb ⟨0,n⟩ false
  match how with
  | .read | .write => .advance p none (again s [all])
  | .spawn => .transfer p s.owner fun w => again {s with owner := w} [all]
  | .range r =>
    if !(Mode.part r).fits n then .stop (.trapped p "workers.write_range outside slice")
    else .advance p none (again s [.launch p k cb r false])
  | .split cut =>
    if cut > n then .stop (.trapped p "workers.split_write cut outside slice")
    else .advance p none (again s [.launch p k cb ⟨0,cut⟩ false,.launch p k cb ⟨cut,n⟩ true])
  | .partition parts =>
    if parts == 0 then .stop (.trapped p "workers.partition needs a positive count")
    else
      let jobs := min n parts
      if jobs > 1 && choice % 2 == 1 then .stop (.trapped p "cannot allocate worker jobs")
      else
        let work := (List.range jobs).map fun i =>
          Work.launch p k cb (piece n jobs i) (i+1 == jobs)
        .advance p none (again s (work ++ [.command (.finish p k false)]))

def parentStep (s : State) (coin : Nat) : Instruction Stage :=
  match s.todo with
  | [] => if s.remote.isEmpty then .stop (.returned []) else .opaque ("",0,0) none (.active s)
  | w::tail =>
    let next := {s with todo := tail}
    match w with
    | .inlineWork l => laneStep l (.active next) fun l' => again next [.inlineWork l']
    | .output n => .advance none (some (Blocks.newline n)) (.active next)
    | .launch p key cb r localOnly =>
      let how := if localOnly || coin % 3 == 1 then Launch.inlineHere
        else if coin % 3 == 2 then .unavailable else .remote
      start next p key cb r how
    | .command op => match op with
      | .submit p k c f => submit next p k c f coin
      | .finish p k take =>
        match s.remote.findIdx? (·.id == k) with
        | some i => pick s i
        | none =>
          if take then .transfer p s.owner fun w => .active {next with owner := w}
          else .advance p none (.active next)
      | .free p => .release p s.owner (.active next)
      | .print p i =>
        if (i+1)*8 > s.owner.size then .stop (.trapped p "bounds")
        else .load p s.owner (i*8) 8 "int" fun v => again next [.output (Pilot.decode v)]

def tick (program : Program) : Stage → Nat → Instruction Stage
  | .setup,_ =>
    .allocate program.origin 1 0 ⟨"[]int",List.replicate (8*program.size) 0,[]⟩
      fun w => .active ⟨program.ops.map Work.command,w,[]⟩
  | .active s,choice =>
    let width := s.remote.length + 1
    match choice % width with
    | 0 => parentStep s (choice / width)
    | i+1 => pick s i

def machine (program : Program) : Flow.Machine where
  Control := Stage
  pointerBytes := 8
  positive := by decide
  start
    | .start .. => some .setup
    | _ => none
  next := tick program

def runtime (program : Program) : Flow.Runtime :=
  ⟨machine program,⟨["main"],[],[("main","proc",[],[])],[]⟩,
    Calls.Mapping.forced (machine program)⟩

def extend (remaining : Flow.Source) : Flow.Source := fun p i =>
  match recognize p i with
  | some program => .accept (runtime program)
  | none => remaining p i

end Production.Standard.Workers
