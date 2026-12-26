import P3GeneralMixedArguments

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

-- There is one heap and one serial counter. While the ordinary
-- evaluator is running, the full caller cursor is suspended. A normal
-- return resumes that cursor, a trap stops both computations.
structure Suspended where
  plan : Plan
  cursor : Caller.Cursor
  views : Views := []
  pending : Option Publication := none

inductive Mode where
  | choose
  | caller (s : Suspended) (serial : Nat)
  | active (s : Suspended) (callee : Control.State Datum)

def Library.project (lib : Library) : Project Datum where
  pointerBytes := 8
  positive := by decide
  table key :=
    (Linking.table [lib.declarations.map fun (_,u) => define u.sig (Replay.procedure u)] key).or
      (lib.additional key)
  entry _ := none
  encode _ := []

def dispatch (s : Suspended) : Option (Invocation × Suspended) := do
  let .code := s.cursor.phase | none
  let .visit p :: rest := s.cursor.todo | none
  let a ← s.plan.calls.lookup p
  return (a,{s with cursor := {s.cursor with todo := rest},pending := a.bound})

def result (a : Invocation) (vs : List Datum) : Replay.Code :=
  match a.bound,a.print,vs with
  | none,none,[] => skip
  | some (.bundle _),none,_ => values vs
  | none,some site,[v] => Replay.stdout site [v]
  | some (.flag ..),none,[.flag _] => values vs
  | some (.view ..),none,[.slice ..] | some (.owner _),none,[.slice ..] => values vs
  | _,_,_ => malformed "invalid mixed result"

def enter (s : Suspended) (n : Nat) (a : Invocation) : Option (Control.State Datum) := do
  let facts ← s.plan.saved.lookup a.site
  return ⟨.call a.target a.site (← operands s.cursor s.views facts a),[.thenDo (result a)],n⟩

def start (plan : Plan) : Mode := .caller ⟨plan,Caller.beginCode plan.code,[],none⟩ 1

def proceed (s : Suspended) (n : Nat) : Flow.Instruction Mode :=
  match dispatch s with
  | some (a,tail) =>
    match enter s n a with
    | some next => .advance a.site none (.active tail next)
    | none => .opaque a.site none (.caller s n)
  | none =>
    match capture s.cursor s.views with
    | some vs => Standard.Calls.Mapping.embed
        (fun cursor => .caller ⟨s.plan,cursor,vs,none⟩ n) (Caller.step s.cursor)
    | none => .opaque ("",0,0) none (.caller s n)

-- Prefix equality includes every earlier outcome, the operands
-- captured at each call and the chosen row operations. Only the
-- continuation of the current call can depend on its result.
structure Prior where
  op : Caller.Op
  callee : Option Invocation
  facts : Option Flags
  outcome : Option Bool
  deriving DecidableEq

def factsAt (script : Script) (op : Caller.Op) : Prior :=
  match op with
  | .visit p => ⟨op,script.calls.lookup p,script.saved.lookup p,script.outcomes.lookup p⟩
  | _ => ⟨op,none,none,none⟩

def earlier (script : Script) (p : Site) : List Prior :=
  (script.code.takeWhile (· != .visit p)).map (factsAt script)

def restAt (script : Script) (p : Site) : List Caller.Op :=
  (script.code.dropWhile (· != .visit p)).drop 1

def compatible (src : Script) (p : Site) (value : Bool) (dst : Script) : Bool :=
  dst.outcomes.lookup p == some value &&
    dst.calls.lookup p == src.calls.lookup p && dst.saved.lookup p == src.saved.lookup p &&
    earlier dst p == earlier src p && dst.code.count (.visit p) == 1

def follow (plan : Plan) (p : Site) (value : Bool) : Option Script :=
  (plan.toScript :: plan.alternatives).find? (compatible plan.toScript p value)

def resumeFlag (s : Suspended) (k p : Site) (b : Bool) : Option Suspended := do
  let a ← s.plan.calls.lookup p
  guard (a.bound == some (.flag k p) && s.cursor.todo == restAt s.plan.toScript p)
  let next ← follow s.plan p b
  return {s with
    plan := ⟨next,s.plan.alternatives⟩
    cursor := {s.cursor with todo := restAt next p}
    pending := none}

def origins (s : Suspended) (sources : List Caller.Use) :=
  sources.mapM fun x => referent s.cursor s.views x.key []

-- Check a complete group against the original suspended cursor.
-- No result is visible to the caller, or as another result's parent,
-- until all of the obligations and destinations have been checked.
structure Delivery where
  key : Site
  path : AccessPath
  owned : Bool

def supply (s : Suspended) (slot : Recipient) (v : Datum) : Option Delivery := do
  let y ← location v
  guard ((s.cursor.cells.lookup slot.key).isNone && (s.views.lookup slot.key).isNone && y.epoch.isSome)
  match slot.parents with
  | none =>
    guard (y.epoch == y.allocation.owner)
    return ⟨slot.key,y,true⟩
  | some xs =>
    let paths ← origins s xs
    guard (y.allocation.owner.isNone && paths.any fun z => Replay.fromInput z y)
    return ⟨slot.key,y,false⟩

def gains (rows : List Delivery) : Safety.BindingEvent :=
  rows.filterMap fun d => if d.owned then some (d.key,d.path.allocation) else none

def install (s : Suspended) (rows : List Delivery) : Suspended :=
  let cells := rows.map (fun d => (d.key,d.path.allocation))
  let views := rows.filterMap fun d => if d.owned then none else some (d.key,Saved.result d.path)
  {s with cursor := {s.cursor with cells := cells ++ s.cursor.cells},
          views := views ++ s.views, pending := none}

def bundle (s : Suspended) (slots : List Recipient) (vs : List Datum) :
    Option (Suspended × Safety.BindingEvent) := do
  guard (!slots.isEmpty && slots.length == vs.length)
  let rows ← (slots.zip vs).mapM fun (k,x) => supply s k x
  guard (rows.map Delivery.key).Nodup
  guard ((gains rows).map fun entry => Production.origin entry.2.base).Nodup
  return (install s rows,gains rows)

-- The caller gets exactly the returned header. A view remains a
-- projection through its actual input, while a fresh or transferred
-- owner introduces a named obligation at the destination.
def publish (s : Suspended) (vs : List Datum) : Option (Suspended × Safety.BindingEvent) := do
  match s.pending,vs with
  | none,[] => return (s,[])
  | some (.bundle slots),_ => bundle s slots vs
  | some (.owner k),[v] =>
    let y ← location v
    guard ((s.cursor.cells.lookup k).isNone && (s.views.lookup k).isNone &&
      y.epoch.isSome && y.epoch == y.allocation.owner)
    return ({s with cursor := s.cursor.bind k y.allocation,pending := none},[(k,y.allocation)])
  | some (.flag k p),[.flag b] => return (← resumeFlag s k p b,[])
  | some (.view k xs),[v] =>
    let y ← location v
    let paths ← origins s xs
    guard ((s.cursor.cells.lookup k).isNone && (s.views.lookup k).isNone &&
      y.allocation.owner.isNone && y.epoch.isSome && paths.any fun z => Replay.fromInput z y)
    return ({s with
      cursor := s.cursor.bind k y.allocation
      views := (k,.result y)::s.views
      pending := none},[])
  | _,_ => none

def continuing (s : Suspended) (st : Control.State Datum) (instr : Flow.Instruction (Control.State Datum)) :
    Flow.Instruction Mode :=
  match st.current,st.stack with
  | .finish (.normal vs),[] =>
    match publish s vs with
    | some (caller,_) => .advance none none (.caller caller st.serial)
    | none => .opaque ("",0,0) none (.active s st)
  | _,_ => Standard.Calls.Mapping.embed (.active s) instr

def next (p : Program) : Mode → Nat → Flow.Instruction Mode
  | .choose,i =>
    match p.plans with
    | [] => .stop (.failed "no execution plan")
    | a::as => .advance none none (start ((a::as)[i]?.getD a))
  | .caller s n,_ => proceed s n
  | .active s st,i => continuing s st (p.lib.project.machine.next st i)

def machine (p : Program) : Flow.Machine where
  Control := Mode
  pointerBytes := 8
  positive := by decide
  start
    | .start .. => some .choose
    | .invoke .. => none
  next := next p

def routeAt (s : Suspended) (w : Window) : Option AccessPath := do
  match s.cursor.phase,s.cursor.todo with
  | .code,.show _ key i::_ | .code,.write _ key i _::_ =>
    let a ← referent s.cursor s.views key [.item i]
    guard (a.allocation == w)
    return a
  | _,_ => Origins.resolve s.plan.code s.cursor w

def routes (p : Program) : Resolve (machine p) := fun q e =>
  match (show Mode from q.2),accessed e.access with
  | .caller s _,some w => (routeAt s w).toList
  | .active _ ⟨.located a _,_,_⟩,some _ => [a]
  | _,_ => []

def names (p : Program) (q : Flow.Config (machine p)) (e : Flow.Move (machine p)) :
    Option Safety.BindingEvent :=
  match (show Mode from q.2) with
  | .caller s _ => Origins.bindings s.plan.code (row (routes p) q e)
  | .active s st =>
    match st.current,st.stack with
    | .finish (.normal vs),[] => (publish s vs).map Prod.snd
    | _,_ => some (Replay.bindings p.lib.project (q.1,st))
  | .choose => some []

theorem uniform {p s st} (ok : Control.single st) (i) :
    next p (.active s st) i = next p (.active s st) 0 := by
  exact congrArg (continuing s st) (Control.uniqueStep (p := p.lib.project) ok i)

end Production.Standard.General.History.SourcePlace.Calls.Mixed
