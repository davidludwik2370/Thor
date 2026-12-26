import P3FinalEnvironment

/- External program behavior. Hide private steps, never an error, a
   published file, a tool response or a displayed result. No relation
   to the source language or to the driver's evidence is assumed. -/
namespace Production.Standard.Final.Boundary.Contracts
open PartC (Platform Tree Input)
open Provision Provision.Process
open ThorInput (Bytes)
set_option autoImplicit false

-- Shared by the Rust compiler process and linked Odin applications.
-- Required alternatives are stronger than mere membership in may.
structure Outcomes (α : Type) where
  may : α → Prop
  must : α → Prop

def Realizes {α : Type} (spec : Outcomes α) (runs : α → Prop) : Prop :=
  (∃ o, runs o) ∧ (∀ o, runs o → spec.may o) ∧ ∀ o, spec.must o → runs o

-- Observations at the OS boundary of an application using the driver
-- protocol. A report is observable, the analyzer's private steps are not.
inductive Event where
  | invoke (call : ThorShipCall.Call) (answer : Option Driver.Return)
  | effect (e : PartC.Effect)
  | notice (n : PartC.Notice)
  | display (body : Display)
  | change
  | write (dir name : String)
  | publish (path : String)
  | issue
  | spawn (request : External.SpawnArgs) (child : Native.Spawn) (status : Notification)
  | exit (status : Int)
  | fault (message : String)

structure Snapshot where
  files : Tree
  stdout : Bytes
  deriving DecidableEq

structure Frame where
  before : Snapshot
  event : Event
  after : Snapshot

-- Even a private step can change the visible snapshot before going
-- silent forever. Only an unchanged snapshot may be elided.
def privateStep (before after : Snapshot) : Option Frame :=
  if before = after then none else some ⟨before,.change,after⟩

-- The nth visible event, absent past the end. An exit or fault is
-- itself visible. A finite stream with no terminal event is silent
-- divergence. One infinite raw run must witness the entire stream.
abbrev Trace := Nat → Option Frame

def Visible (raw trace : Trace) : Prop :=
  ∀ i f, trace i = some f ↔ ∃ n, ((List.range n).filterMap raw)[i]? = some f

-- None is terminal padding only. Count native invocations, never
-- internal instructions, when querying the next resource allowance.
abbrev Cursor (w : World) := Option (w.host.view.State × Nat)

def step (w : World) (p : Platform) (cwd : String) (state : Cursor w)
    (out : Option Frame) (next : Cursor w) : Prop :=
  match state with
  | none => out = none ∧ next = none
  | some (q,index) =>
    let h := w.host.view
    let fs := h.files q
    let snapshot := fun r => Snapshot.mk (h.files r) (h.stdout r)
    let move := fun reply count (event : Option Event) =>
      let r := h.resume q reply
      let frame := match event with
        | some e => some (Frame.mk (snapshot q) e (snapshot r))
        | none => privateStep (snapshot q) (snapshot r)
      out = frame ∧ next = some (r,count)
    let emit := fun e => move .next index (some e)
    let stop := fun e => out = some ⟨snapshot q,e,snapshot q⟩ ∧ next = none
    match h.current q with
    | .internal | .prepare _ | .discard => move .next index none
    | .issue => emit .issue
    | .cache _ delivered => move (.cache delivered) index none
    | .vet (.printed _ body) => emit (.display body)
    | .vet _ => move .next index none
    | .host e => emit (.effect e)
    | .notice n => emit (.notice n)
    | .write dir name => emit (.write dir name)
    | .publish path => emit (.publish path)
    | .invoke call =>
      let r := Driver.result (External.invoke (tools w)) ⟨p,cwd,index,none⟩ call fs
      move (.tool r) (index+1) (some (.invoke call r))
    | .spawn args =>
      let ctx := PartC.Context.start args.argv ⟨[],[],[],[],[],args.stdin⟩
      ∃ child o, External.handoff fs args = some child ∧
        Observed w.host.motion (w.host.application p child.image ctx) o ∧
        move (.wait (notify o)) index (some (.spawn args child (notify o)))
    | .exit n => stop (.exit n)
    | .fault msg => stop (.fault msg)

def Runs (w : World) (p : Platform) (x : Input) (initial : w.host.view.State)
    (trace : Trace) : Prop :=
  ∃ (states : Nat → Cursor w) (raw : Trace), states 0 = some (initial,0) ∧
    (∀ i, step w p x.cwd (states i) (raw i) (states (i+1))) ∧ Visible raw trace

-- A dead end in another reachable branch cannot disappear just
-- because some different execution reaches an exit.
inductive Reached (w : World) (p : Platform) (cwd : String) (start : Cursor w) :
    Cursor w → Prop where
  | initial : Reached w p cwd start start
  | more {q r event} : Reached w p cwd start q → step w p cwd q event r →
      Reached w p cwd start r

def Progress (w : World) (p : Platform) (x : Input) (initial : w.host.view.State) :=
  ∀ q, Reached w p x.cwd (some (initial,0)) q → ∃ event r, step w p x.cwd q event r

end Production.Standard.Final.Boundary.Contracts
