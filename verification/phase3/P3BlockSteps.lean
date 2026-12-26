import P3Blocks
import P3Arena

namespace Production.Standard.Blocks
open PartC
open Flow (Instruction)
set_option autoImplicit false

inductive Cleanup where
  | free (p : Site) (w : Window)
  | ticket (p : Site) (slot : Slot)
  | nested (p : Site) (owned : Tickets.Key)

structure ScopeFrame where
  todo : List Stmt
  cleanup : List Cleanup := []

structure State where
  frames : List ScopeFrame
  numbers : List (Slot × Word) := []
  buffers : List (Slot × Window) := []
  returning : Bool := false
  binding : Option Site := none
  arenas : Arena.Stack := []
  pool : Tickets.Pool := {}

def State.value (s : State) : Atom → Option Word
  | .num n => some n
  | .read name => s.numbers.lookup name

def State.eval (s : State) : Term → Option Word
  | .atom v => s.value v
  | .binary op a b => do
    let x ← s.value a
    let y ← s.value b
    return match op with
      | .plus => x+y
      | .minus => x-y
      | .times => x*y

def State.test (s : State) : Test → Option Bool
  | .present slot pos => some (s.pool.valid slot == pos)
  | .flag slot pos => do return ((← s.numbers.lookup slot) != 0) == pos
  | .lit b => some b
  | .eq a b => do return (← s.value a) == (← s.value b)
  | .lt a b => do return (← s.value a).slt (← s.value b)

def State.bindInt (s : State) (slot : Slot) (x : Word) : State :=
  {s with numbers := (slot,x) :: s.numbers.filter (fun item => item.1 != slot)}

def State.bindView (s : State) (slot : Slot) (w : Window) : State :=
  {s with buffers := (slot,w) :: s.buffers.filter (fun item => item.1 != slot)}

def newline (x : Word) : Effect :=
  .io "stdout" (ThorFrontResolve.spelling (toString x.toInt ++ "\n"))


-- A zero-size, generation-zero sentinel carries nil in the value
-- environment. It never denotes a graph allocation (at least 16 bytes).
def State.graphRef (s : State) (name : Nat) : Option Ref := do
  let w ← s.buffers.lookup name
  guard (w.size != 0)
  return w.base

def graphResume (more : State) (outer : List ScopeFrame) (todo : List Stmt)
    (pending : List Cleanup) (p : Site) (size : Nat) : Graph.Resume State where
  again work := {more with frames := ⟨.work p size work :: todo,pending⟩::outer}
  done := more
  bind dst r := more.bindView dst (match r with
    | some ref => Graph.view size ref
    | none => Graph.view 0 ⟨0,0,0⟩)
  number dst x := more.bindInt dst x

def graphStep (more : State) (outer : List ScopeFrame) (todo : List Stmt)
    (pending : List Cleanup) (p : Site) (size : Nat) (op : GraphOp) :
    Option (Instruction State) := do
  let k := graphResume more outer todo pending p size
  let localCell := fun (dst : Slot) (w : Window) =>
    {more.bindView dst w with frames := ⟨todo,.free p w :: pending⟩::outer}
  match op with
  | .create dst init =>
    return .allocate p dst dst (Graph.node size (← more.value init)) (localCell dst)
  | .shallow src dst =>
    -- Capture bytes and the original edge identities once, without
    -- recursively copying any referenced records.
    let w ← more.buffers.lookup src
    -- Use an intermediate work item to keep the read and allocation
    -- as separate heap events.
    return .load p w 0 size "record" fun v =>
      {more with frames := ⟨.stack p dst v :: todo,pending⟩::outer}
  | .wire dst off target =>
    return .store p (← more.buffers.lookup dst) off
      (Graph.pointer (← more.graphRef target)) more
  | .alias src fields dst =>
    return Graph.issue p size k (.follow (more.graphRef src) fields (.alias dst))
  | .read src fields dst =>
    return Graph.issue p size k (.follow (more.graphRef src) fields (.fetch dst))
  | .write src fields val =>
    return Graph.issue p size k (.follow (more.graphRef src) fields (.write (← more.value val)))
  | .walk src goal =>
    match more.graphRef src with
    | some root => return Graph.issue p size k (.scan root goal ⟨[root],[]⟩)
    | none =>
      match goal with
      | .copy dst => return .advance p none (k.bind dst none)
      | .dispose => return .advance p none more

def flagLine (b : Bool) : Effect :=
  .io "stdout" (ThorFrontResolve.spelling (if b then "true\n" else "false\n"))

-- A nested owner stores its own strong ticket. Issue one cleanup
-- frame before resuming the old continuation, even on early return.
def releaseTicket (p : Site) (next : State) (ticket : Tickets.Handle) : Instruction State :=
  let result := next.pool.close ticket
  let saved := {next with pool := result.next}
  match result.reclaim with
  | none => .advance p none saved
  | some (w,none) => .release p w saved
  | some (w,some owned) =>
    .release p w {saved with frames := ⟨[],[.nested p owned]⟩ :: saved.frames}

def full (p : Site) : Instruction State := .stop (.trapped p "shared handle generations exhausted")

def newTicket (next : State) (p : Site) (dst : Slot) (t : Tickets.Shape)
    (child : Tickets.Handle) (data : Value) : Instruction State :=
  if next.pool.count t ≥ 2^64-1 then full p
  else .allocate p dst dst data fun w =>
    {next with pool := next.pool.install dst t child w}

def shareStep (next : State) (outer : List ScopeFrame) (todo : List Stmt)
    (pending : List Cleanup) (p : Site) (op : ShareOp) : Option (Instruction State) := do
  let pool := next.pool
  let bind (v : Tickets.Pool) := {next with pool := v}
  let acquire (dst : Slot) (v : Tickets.Handle) (k : VetTickets.Kind) : Instruction State :=
    match pool.issue v k with
    | none => full p
    | some (after,h) => .advance p none (bind (after.bind dst h))
  let save (target : CopyDest) (cell : Value) :=
    {next with frames := ⟨.share p (.saved cell target) :: todo,pending⟩::outer}
  let stop (msg : String) : Instruction State := .stop (.trapped p msg)
  match op with
  | .create dst ty x =>
    return newTicket next p dst ⟨ty,0⟩ none (Pilot.encode (← next.value x))
  | .acquire src dst k => return acquire dst (pool.atSlot src) k
  | .alias src dst => return .advance p none (bind (pool.bind dst (pool.atSlot src)))
  | .parent src dst shape =>
    match pool.issue (pool.atSlot src) .strong with
    | none => return full p
    | some (_,none) => return .advance p none (bind (pool.bind dst none))
    | some (retained,some owned) =>
      return newTicket (bind retained) p dst shape (some owned) (Graph.pointer owned.generation)
  | .child src dst =>
    let some parent := pool.access src false |
      return .advance p none (bind (pool.bind dst none))
    -- Each child acquisition uses the parent's private strong ticket
    -- and gives the caller a new one. No caller can write this link.
    let some (after,h) := pool.issue parent.child .strong | return full p
    return .load p (parent.view false) 0 8 "pointer" fun _ => bind (after.bind dst h)
  | .valid src dst =>
    let active := pool.valid src
    match dst with
    | none => return .advance p (flagLine active) next
    | some out => return .advance p none (next.bindInt out (if active then 1 else 0))
  | .get src dst =>
    let some c := pool.access src false | return stop "shared.get needs a live read or write guard"
    return .load p (c.view false) 0 8 "int" fun v =>
      let word := Pilot.decode v
      match dst with
      | some out => next.bindInt out word
      | none =>
        let showIt := if c.shape.base == .bool then
            Stmt.printFlag p (.num word) else .print p (.num word)
        {next with frames := ⟨showIt::todo,pending⟩::outer}
  | .set src x =>
    let some c := pool.access src true | return stop "shared.set needs a live write guard"
    return .store p (c.view true) 0 (Pilot.encode (← next.value x)) next
  | .close src later =>
    if later then
      return .advance none none {next with frames := ⟨todo,.ticket p src :: pending⟩::outer}
    return releaseTicket p next (pool.atSlot src)
  | .copy src target =>
    match target with
    | .exported _ =>
      let some c := pool.access src false | return stop "shared.copy_slice needs a live guard"
      return .load p (c.view false) 0 8 "int" (save target)
    | .replace writer =>
      if (pool.access writer true).isNone then
        return stop "shared.replace_copy needs a live writer"
      return .load p (← next.buffers.lookup src) 0 8 "int" (save target)
    | .owner _ => return .load p (← next.buffers.lookup src) 0 8 "int" (save target)
  | .saved cell target =>
    match target with
    | .owner dst => return newTicket next p dst ⟨.slice,0⟩ none cell
    | .exported dst => return .allocate p dst dst cell (next.bindView dst)
    | .replace writer =>
      let k ← pool.atSlot writer
      let c ← pool.access writer true
      -- The old payload remains live until after the copy. Changing
      -- backing storage does not change the identity of the handle.
      return .allocate p writer writer cell fun fresh =>
        {bind (pool.insert k.generation {c with data := fresh}) with
          frames := ⟨[],[.free p c.data]⟩::next.frames}

-- The rest of a block is suspended under its active inner scopes.
-- On return, skip all remaining statements, including loop re-entry,
-- but run each registered cleanup before leaving its scope.
def statement (s : State) (outer : List ScopeFrame) (todo : List Stmt)
    (pending : List Cleanup) (stmt : Stmt) : Option (Instruction State) := do
  let frames := (⟨todo,pending⟩ : ScopeFrame) :: outer
  let more := {s with frames}
  match stmt with
  | .printFlag p a => return .advance p (flagLine ((← s.value a) != 0)) more
  | .share p op => shareStep more outer todo pending p op
  | .graph p size op => graphStep more outer todo pending p size op
  | .work p size task => return Graph.issue p size (graphResume more outer todo pending p size) task
  | .stack p dst v =>
    return .allocate p dst dst v fun w =>
      {more.bindView dst w with frames := ⟨todo,.free p w :: pending⟩::outer}
  | .assign p slot val =>
    return .advance p none (more.bindInt slot (← s.eval val))
  | .arena p =>
    return .allocate p p.2.1 p.2.1 Arena.record fun w =>
      {more with arenas := Arena.install s.arenas p frames.length w}
  | .make p name slot =>
    return .allocate p slot slot (Pilot.encode 0) fun w =>
      {(more.bindView slot w) with binding := some name, arenas := Arena.retain s.arenas w}
  | .alias p slot source =>
    let w ← s.buffers.lookup source
    return .advance p none (more.bindView slot (← w.project 0 w.size true))
  | .fetch p name slot source =>
    return .load p (← s.buffers.lookup source) 0 8 "int" fun v =>
      {(more.bindInt slot (Pilot.decode v)) with binding := some name}
  | .put p dst val =>
    return .store p (← s.buffers.lookup dst) 0 (Pilot.encode (← s.eval val)) more
  | .free p name delayed =>
    let w ← s.buffers.lookup name
    if delayed then
      return .advance none none {s with frames := ⟨todo,.free p w :: pending⟩ :: outer}
    return .release p w more
  | .print p a => return .advance p (newline (← s.value a)) more
  | .branch p cond yes no =>
    let body := if ← s.test cond then yes else no
    return .advance p none {s with frames := ⟨body,[]⟩ :: frames}
  | .repeatWhile p cond body =>
    if ← s.test cond then return .advance p none {s with frames := ⟨body,[]⟩ :: s.frames}
    return .advance p none more
  | .ret p => return .advance p none {more with returning := true}

-- Do not pop a scope until every arena at that depth has been
-- destroyed. The saved continuation of a returning frame is dead.
def drain (s : State) (outer : List ScopeFrame) : Instruction State :=
  let again : State := {s with frames := ⟨[],[]⟩::outer}
  match Arena.unwind (outer.length+1) s.arenas with
  | .leave => .advance none none {s with frames := outer}
  | .free p w next => .release p w {again with arenas := next}
  | .returnTo p _ next => .advance p none {again with arenas := next}
  | .inconsistent => .stop (.failed "invalid source arena chain")

def step (s : State) : Instruction State :=
  match s.binding, s.frames with
  | some p,_ => .advance p none {s with binding := none}
  | _,[] => .stop (.returned [])
  | _,current :: outer =>
    match s.returning,current.todo with
    | false,stmt :: rest =>
      (statement s outer rest current.cleanup stmt).getD
        (.stop (.failed "unbound local in the source judgment"))
    | _,_ =>
      match current.cleanup with
      | [] => drain s outer
      | .ticket p slot :: remaining =>
        releaseTicket p {s with frames := ⟨[],remaining⟩ :: outer} (s.pool.atSlot slot)
      | .nested p h :: remaining =>
        releaseTicket p {s with frames := ⟨[],remaining⟩ :: outer} (some h)
      | .free p w :: remaining =>
        .release p w {s with frames := ⟨[],remaining⟩ :: outer}

def begin (script : Script) : State :=
  {frames := [⟨script.statements,[]⟩],binding := some script.entry}

def machine (script : Script) : Flow.Machine where
  Control := State
  pointerBytes := 8
  positive := by decide
  start
    | .start .. => some (begin script)
    | _ => none
  next s _ := step s

def run (script : Script) : Flow.Runtime :=
  ⟨machine script,⟨["main"],[],[("main","proc",[],[])],[]⟩,fun _ _ => True⟩

def plan (script : Script) : Flow.Plan :=
  match script.errors with
  | [] => .accept (run script)
  | e :: es => .reject e es

def recognize (p : Platform) (input : Origins.Prepared) : Option Script := do
  guard (Reference.plain p input.command)
  let [f] := input.entries | none
  guard (f.name == "main.thor")
  read (Origins.key f.dir f.name) f.raw

def extend (more : Flow.Source) : Flow.Source := fun p input =>
  match recognize p input with
  | some script => plan script
  | none => more p input

theorem protectsReturn (p w tail outer rest ns vs) :
    step ⟨⟨rest,.free p w :: tail⟩ :: outer,ns,vs,true,none,[],{}⟩ =
    .release p w ⟨⟨[],tail⟩ :: outer,ns,vs,true,none,[],{}⟩ := rfl

theorem nextCleanup (p w tail outer ns vs flag) :
    step ⟨⟨[],.free p w :: tail⟩ :: outer,ns,vs,flag,none,[],{}⟩ =
    .release p w ⟨⟨[],tail⟩ :: outer,ns,vs,flag,none,[],{}⟩ := by cases flag <;> rfl

theorem assigned (s : State) (slot x) : (s.bindInt slot x).value (.read slot) = some x := by
  simp [State.value,State.bindInt]

theorem different (s : State) (slot other x) (apart : slot ≠ other) :
    (s.bindInt slot x).value (.read other) = s.value (.read other) := by
  simp only [State.bindInt, State.value,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm apart)]
  generalize s.numbers = xs
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases eq : y.1 = slot
    · simp [List.lookup,eq,beq_eq_false_iff_ne.mpr (Ne.symm apart),ih]
    · simp [List.lookup,eq,ih]

end Production.Standard.Blocks
