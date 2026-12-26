import P3RowMain

/- Specialize body paths by the actual Boolean arguments. The helper
   actions remain in source order, including actions on other parameters.
   Allocation failure is possible only on a growth attempt. Caller and
   callee have distinct scopes for deferred releases. -/
namespace Production.Standard.Contracts.Rows.Caller
open PartC
set_option autoImplicit false

-- Counts are numbers of elements. Addresses and authority come from
-- runtime values, not the path enumeration.
inductive Op where
  | visit (p : Site)
  | create (p key : Site) (count : Nat) (table : Bool)
  | populate (p key : Site) (i remaining width : Nat)
  | write (p key : Site) (i : Nat) (v : BitVec 64)
  | show (p key : Site) (i : Nat)
  | grow (p key : Site) (old new : Nat)
  | move (p src dst : Site) (index : Option Nat)
  | row (p dst source : Site) (i : Nat)
  | release (p key : Site)
  | traverse (p key : Site) (i remaining : Nat)
  deriving DecidableEq

inductive Cell where
  | vacant
  | owner (received : Bool)
  | table (count : Nat) (ready : Bool)
  | list (size cap : Nat)
  | drained (atCall : Site)
  | moved (atCall : Site)
  | closed
  | aliasRow (source : Site)
  deriving DecidableEq

structure Frame where
  vars : List (Site × Cell) := []
  flags : List (Site × Bool) := []
  pending : List (Site × Use) := []
  code : List Op := []

def Frame.put (s : Frame) (key : Site) (v : Cell) :=
  {s with vars := (key,v)::s.vars}

def Frame.emit (s : Frame) (op : Op) := {s with code := op::s.code}

def Frame.fetch (s : Frame) (u : Use) : Check Cell := do
  let v ← obtain? (s.vars.lookup u.key)
  if let .moved atCall := v then return ← reject u.site [atCall] "contract-take"
  return v

def Frame.flag (s : Frame) : Flag → Check Bool
  | .const b => pure b
  | .value x => obtain? (s.flags.lookup x)

def dispose (s : Frame) (p : Site) (u : Use) : Check Frame := do
  let v ← s.fetch u
  let next := (s.put u.key .closed)
  match v with
  | .owner _ | .drained _ => return next.emit (.release p u.key)
  | .list 0 cap =>
    if cap == 0 then return next.emit (.visit p)
    return next.emit (.release p u.key)
  | .table _ false => return next.emit (.release p u.key)
  | .vacant => return next.emit (.visit p)
  | _ => outside

-- A list drain visits the live rows without shortening the actual list.
-- No further append or second drain is admitted after a nonempty drain.
def empty (s : Frame) (p : Site) (u : Use) (cause : Site) : Check Frame := do
  match ← s.fetch u with
  | .table n true => return (s.put u.key (.drained cause)).emit (.traverse p u.key 0 n)
  | .list n _ =>
    if n == 0 then return s.emit (.visit p)
    return (s.put u.key (.drained cause)).emit (.traverse p u.key 0 n)
  | .drained _ => reject u.site [] "contract-drain"
  | _ => outside

def capacity (n : Nat) := max (2*n) 8

def transfer (s : Frame) (atCall p : Site) (src dst : Use) (index : Option Nat) :=
  ((s.put src.key (.moved atCall)).emit (.move p src.key dst.key index))

-- A zero-count append when spare capacity already exists is infeasible,
-- not a source error. All other unhandled operations defer to later rules.
def applyAction (a : Call) (s : Frame) (step : Action) : Check (Option Frame) := do
  let src ← obtain? (a.inputs.lookup step.root)
  let p := step.site
  match step.event with
  | .outer => return some (← dispose s p src)
  | .rows => return some (← empty s p src a.atCall)
  | .put binder =>
    let dst ← obtain? (a.inputs.lookup binder)
    let .owner _ ← s.fetch src | outside
    let .vacant ← s.fetch dst | outside
    let t := transfer s a.atCall p src dst none
    return some (t.put dst.key (.owner true))
  | .append binder inserted =>
    let dst ← obtain? (a.inputs.lookup binder)
    let .owner _ ← s.fetch src | outside
    let .list n cap ← s.fetch dst | outside
    require (decide (n ≤ cap))
    if !inserted then
      if n < cap then return none
      return some (s.emit (.visit p))
    let limit := if n == cap then capacity cap else cap
    require (decide (limit*16 < 2^63))
    let grown := if n == cap then s.emit (.grow p dst.key cap limit) else s
    let t := transfer grown a.atCall p src dst (some n)
    return some (t.put dst.key (.list (n+1) limit))

def call (s : Frame) (a : Call) : Check (List (Bool × Frame)) := do
  -- An early return does not exempt the caller from entry conditions.
  for formal in a.formals do
    let arg ← obtain? (a.inputs.lookup formal.binder)
    match formal.shape, ← s.fetch arg with
    | .flat, .owner _ | .emptySlot, .vacant | .rows, .table _ true | .list, .list .. => pure ()
    | .rows, .drained _ => reject arg.site [] "contract-drain"
    | _, _ => outside
  let actual ← a.flags.mapM fun (key,f) => do pure (key,← s.flag f)
  let compatible := a.paths.filter fun path =>
    actual.all fun (k,b) => (path.flags.lookup k).all (· == b)
  let all ← compatible.mapM fun path => do
    let after ← path.log.foldlM (fun st op => do
      let some state := st | return none
      applyAction a state op) (some (s.emit (.visit a.atCall)))
    return after.map (outcome path,·)
  let results := all.filterMap id
  require (!results.isEmpty)
  return results

def select (s : Frame) : Condition → Check (List (Bool × Frame))
  | .flag x => do return [(← s.flag x,s)]
  | .call a => call s a

def usable (s : Frame) (p key : Site) : Check Unit := do
  match ← s.fetch ⟨key,p⟩ with
  | .owner _ => return ()
  | .aliasRow table =>
    let .table _ true ← s.fetch ⟨table,p⟩ | outside
  | _ => outside

def simple (s : Frame) : Stmt → Check (List Frame)
  | .new p key k n => do
    match k with
    | .slice =>
      if n == 0 then return [s.put key .vacant]
      return [(s.put key (.owner false)).emit (.create p key n false)]
    | .list => return [s.put key (.list 0 0)]
    | .table => return [(s.put key (.table n false)).emit (.create p key n true)]
    | .flag => outside
  | .fill p key n => do
    let .table count false ← s.fetch ⟨key,p⟩ | outside
    return [(s.put key (.table count true)).emit (.populate p key 0 count n)]
  | .index p key table i => do
    match ← s.fetch ⟨table,p⟩ with
    | .table count true =>
      require (decide (i < count))
      return [(s.put key (.aliasRow table)).emit (.row p key table i)]
    | .drained _ => reject p [] "contract-drain"
    | _ => outside
  | .store p key i v => do
    usable s p key
    return [s.emit (.write p key i v)]
  | .print p key i => do
    usable s p key
    return [s.emit (.show p key i)]
  | .free p u later => do
    if later then return [{s with pending := (p,u)::s.pending}]
    return [← dispose s p u]
  | .releaseItem u _ => do
    match ← s.fetch u with
    | .drained _ => reject u.site [] "contract-drain"
    | _ => outside
  | .each p u => do return [← empty s p u p]
  | .call a => do return (← call s a).map Prod.snd
  | .save key neg x => do
    return (← select s x).map fun (b,t) => {t with flags := (key,b != neg)::t.flags}
  | .branch .. => outside

def expand : Nat → List Stmt → Frame → Check (List Frame)
  | 0,_,_ => outside
  | fuel+1,code,s => do
    let paths ← code.foldlM (fun states stmt => do
      let entries ← states.mapM fun t => do
        if let .branch neg cond yes no := stmt then
          let groups ← (← select t cond).mapM fun (b,next) =>
            expand fuel (if b != neg then yes else no) next
          return groups.flatten
        simple t stmt
      return entries.flatten) [{s with pending := []}]
    paths.mapM fun t => do
      let k ← t.pending.foldlM (fun u job => dispose u job.1 job.2) t
      return {k with pending := s.pending}

def released (c : Cell) : Bool :=
  match c with
  | .vacant | .closed | .moved _ | .aliasRow _ => true
  | _ => false

def complete (s : Frame) :=
  s.pending.isEmpty && (s.vars.map Prod.fst).eraseDups.all fun x =>
    (s.vars.lookup x).any released

def paths (weight : Nat) (code : List Stmt) : Check (List (List Op)) := do
  let results ← expand weight code {}
  require (!results.isEmpty && results.all complete)
  return results.map fun s => s.code.reverse

end Production.Standard.Contracts.Rows.Caller
