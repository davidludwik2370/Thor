import P3GeneralMixedSyntax

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

-- Caller.Cell.aliasRow records one required parent. Keep any
-- additional parents at the same binding site, transitively flattened.
abbrev Additional := List (Site × List Site)

def liveRoot (s : Caller.Frame) (atUse k : Site) : Contracts.Check Unit := do
  match ← s.fetch ⟨k,atUse⟩ with
  | .table _ true | .list .. | .owner _ => pure ()
  | .drained p => Contracts.reject atUse [p] "contract-drain"
  | _ => Contracts.outside

def rootOf (s : Caller.Frame) (deps : Additional) (u : Caller.Use) :
    Contracts.Check (List Site) := do
  match ← s.fetch u with
  | .owner _ => return [u.key]
  | .aliasRow parent =>
    let roots := parent :: (deps.lookup u.key).getD []
    Contracts.require (roots.all fun k => (liveRoot s u.site k).isOk)
    return roots
  | _ => Contracts.outside

def available (s : Caller.Frame) (deps : Additional) (u : Caller.Use) : Contracts.Check Unit := do
  let _ ← rootOf s deps u
  return ()

def advance (s : Caller.Frame) (deps : Additional) (cmd : Caller.Stmt) : Contracts.Check (List Caller.Frame) := do
  match cmd with
  | .index p key table i =>
    if let .list n _ ← s.fetch ⟨table,p⟩ then
      Contracts.require (decide (i < n))
      return [(s.put key (.aliasRow table)).emit (.row p key table i)]
    Caller.simple s cmd
  | .store p key i value =>
    available s deps ⟨key,p⟩
    return [s.emit (.write p key i value)]
  | .print p key i =>
    available s deps ⟨key,p⟩
    return [s.emit (.show p key i)]
  | _ => Caller.simple s cmd

abbrev Flags := List (Site × Bool)

structure Pending where
  env : Caller.Frame := {}
  calls : List (Site × Invocation) := []
  extra : Additional := []
  saved : List (Site × Flags) := []
  outcomes : Flags := []

def sources (s : Pending) (us : List Caller.Use) : Contracts.Check (List Site) := do
  let rows ← us.mapM (rootOf s.env s.extra)
  return rows.flatten.eraseDups

def allowed (s : Pending) (args : List Actual) : Contracts.Check Unit := do
  let groups ← args.mapM fun x => rootOf s.env s.extra x.use
  Contracts.require (args.all fun x => !x.linear ||
    ((s.env.vars.lookup x.use.key).any (fun v => match v with | .owner _ => true | _ => false) &&
      groups.flatten.count x.use.key == 1))

def changesOwner (answer : Option Bool) (x : Actual) :=
  x.linear && x.contract.clause.test.all fun t => answer == some t.positive

def change (site : Site) (answer : Option Bool) (s : Caller.Frame) (x : Actual) :=
  if changesOwner answer x then s.put x.use.key (.moved site) else s

-- Resolve every borrow against the caller before the call. No view
-- can use a sibling result as its own parent.
def bindAll (prior : Pending) (slots : List Recipient) (base : Pending) :
    Contracts.Check Pending := do
  Contracts.require (!slots.isEmpty && decide (slots.map Recipient.key).Nodup)
  slots.foldlM (fun state slot => do
    Contracts.require (state.env.vars.lookup slot.key).isNone
    match slot.parents with
    | none => return {state with env := state.env.put slot.key (.owner true)}
    | some us =>
      let root::rest ← sources prior us | Contracts.outside
      return {state with env := state.env.put slot.key (.aliasRow root)
                         extra := (slot.key,rest)::state.extra}) base

-- The two continuations of a guard are checked independently. The
-- actual callee result chooses which one is entered at runtime.
def schedule (s : Pending) (a : Invocation) : Contracts.Check (List Pending) := do
  let args := a.args.filterMap Operand.storage
  allowed s args
  let base := s.env.emit (.visit a.site)
  let common := {s with calls := (a.site,a)::s.calls, saved := (a.site,s.env.flags)::s.saved}
  let after := fun answer => args.foldl (change a.site answer) base
  match a.bound with
  | none => return [{common with env := after none}]
  | some (.bundle slots) =>
    return [← bindAll s slots {common with env := after none}]
  | some (.owner k) => return [{common with env := (after none).put k (.owner true)}]
  | some (.view k choices) =>
    let root::rest ← sources s choices | Contracts.outside
    return [{common with
      env := (after none).put k (.aliasRow root)
      extra := (k,rest)::s.extra}]
  | some (.flag k atCall) =>
    Contracts.require (atCall == a.site)
    return [false,true].map fun b => {common with
      env := {(after (some b)) with flags := (k,b)::s.env.flags}
      outcomes := (a.site,b)::s.outcomes}

-- Schedule flat calls at the exact point between two row actions.
-- Every branch, including allocator refusal, gets its own schedule.
-- A block unwinds only the defers it installed.
def expand : Nat → List Instruction → Pending → Contracts.Check (List Pending)
  | 0,_,_ => Contracts.outside
  | n+1,code,start => do
    let paths ← code.foldlM (fun states stmt => do
      let groups ← states.mapM fun s => do
        match stmt with
        | .act cmd =>
          return (← advance s.env s.extra cmd).map fun next => {s with env := next}
        | .call a =>
          schedule s a
        | .choose neg test yes no =>
          let paths ← (← Caller.select s.env test).mapM fun (b,t) =>
            expand n (if b != neg then yes else no) {s with env := t}
          return paths.flatten
      return groups.flatten) [{start with env := {start.env with pending := []}}]
    paths.mapM fun s => do
      let t ← s.env.pending.foldlM (fun u job => Caller.dispose u job.1 job.2) s.env
      return {s with env := {t with pending := start.env.pending}}

structure Script where
  code : List Caller.Op
  calls : List (Site × Invocation)
  saved : List (Site × Flags)
  outcomes : Flags
  deriving DecidableEq

structure Plan extends Script where
  alternatives : List Script

def plan (s : Pending) : Option Script := do
  guard (s.calls.map Prod.fst).Nodup
  let code := s.env.code.reverse
  guard (s.calls.all fun (p,a) => a.site == p && code.count (.visit p) == 1)
  return ⟨code,s.calls,s.saved,s.outcomes⟩

def assemble (pool : List Script) := pool.map fun b => Plan.mk b pool

structure Program where
  lib : Library
  plans : List Plan

-- Leak freedom is a separate judgment. Don't discard a branch
-- just because its final frame still holds a named owner.
def read (host : Platform) (req : Production.Origins.Prepared) : Option Program := do
  let hs ← headers host req
  let lib ← link hs.slices
  let root := hs.main
  let code ← parse lib root.weight ⟨hs.lists,[],hs.fmt⟩ (Contracts.Rows.lines root.body)
  let branches ← (expand root.weight code {}).toOption
  guard (!branches.isEmpty && branches.all (·.env.pending.isEmpty))
  return ⟨lib,assemble (← branches.mapM plan)⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed
