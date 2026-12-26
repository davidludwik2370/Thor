import ThorBoundary
import ThorIndex
import ThorIndexProgram

/- Core 2. Shared ABI and observations. The source and generated terms live
   in separate languages. No program contains a Lean function, a claimed
   execution trace, a typing derivation, or the other program. -/
namespace ThorTyped
open ThorSemantics

structure Key where
  packageId : Nat
  declaration : Nat
  specialization : Nat
  deriving DecidableEq, Repr

structure Site where
  file : Nat
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

def Site.ok (s : Site) := decide (s.first < s.last)

inductive WordSize | w32 | w64 deriving DecidableEq, Repr
structure Config where
  word : WordSize := .w64
  -- Effective policies of this resolved region, after command and file flags.
  checked : Bool := true
  assertions : Bool := true
  typeAssertions : Bool := true
  fromEnd : Bool := true
  deriving DecidableEq, Repr

def Config.bytes (c : Config) := match c.word with | .w32 => 4 | .w64 => 8
def Config.high (c : Config) := c.bytes * 8 - 1
def Config.limit (c : Config) := (2 : Int)^c.high
def Config.fits (c : Config) (n : Int) := decide (-c.limit ≤ n ∧ n < c.limit)
def Config.wrap (c : Config) (n : Int) := ThorCore.reprInt ⟨c.high,true⟩ n

theorem wrapped (c : Config) (n : Int) : c.fits (c.wrap n) = true := by
  apply decide_eq_true
  simpa [Config.limit, Config.wrap] using ThorCore.fits ⟨c.high,true⟩ n

-- A place is a writable cell identity, never an integer or a public
-- language pointer. 'absent' is solely a syntactic slice endpoint.
inductive TypeOf where
  | int | flag | view (writable : Bool) | place | unit | absent
  deriving DecidableEq, Repr

structure Layout where
  size : Nat
  alignment : Nat
  deriving DecidableEq, Repr

def layout (c : Config) : TypeOf → Layout
  | .flag => ⟨1,1⟩
  | .view _ => ⟨2*c.bytes,c.bytes⟩
  | .int | .place => ⟨c.bytes,c.bytes⟩
  | .unit | .absent => ⟨0,1⟩

structure Slot where
  key : Key
  ty : TypeOf
  abi : Layout
  -- Optional static length for array places passed as views.
  extent : Option Nat := none
  deriving DecidableEq, Repr

structure Effects where
  reads : Bool := false
  writes : Bool := false
  calls : Bool := false
  deriving DecidableEq, Repr

-- One expression region, including its closed set of scalar imports.
-- Imported operations in this fragment take one word and return a word.
structure Interface where
  entry : Key
  params : List Slot
  imports : List Key
  result : TypeOf
  resultLayout : Layout
  effects : Effects
  deriving DecidableEq, Repr

def publicValue : TypeOf → Bool
  | .int | .flag | .view _ => true
  | _ => false

def Interface.lookup (h : Interface) (k : Key) : Option TypeOf :=
  (h.params.find? fun x => x.key == k).map Slot.ty

def Interface.extent (h : Interface) (k : Key) : Option Nat :=
  (h.params.find? fun x => x.key == k).bind Slot.extent

def Slot.ok (s : Slot) (c : Config) : Bool :=
  publicValue s.ty && s.abi == layout c s.ty &&
    match s.extent, s.ty with
    | none, _ => true
    | some n, .view _ => c.fits n
    | _,_ => false

def Interface.ok (h : Interface) (c : Config) : Bool :=
  (h.params.all fun p => p.ok c) &&
  (publicValue h.result || h.result == .unit) && h.resultLayout == layout c h.result &&
  decide (h.entry :: (h.params.map Slot.key ++ h.imports)).Nodup

inductive Value where
  | num (n : Int) | bit (b : Bool) | slice (v : View)
  | cell (root position : Nat) | unit | absent
  deriving DecidableEq

def Value.ty : Value → TypeOf
  | .num _ => .int
  | .bit _ => .flag
  | .slice v => .view v.writable
  | .cell .. => .place
  | .unit => .unit
  | .absent => .absent

inductive Event where
  | call (atSite : Site) (callee : Key) (argument : Int)
  | reply (callee : Key) (value : Int)
  | write (root position : Nat) (value : Int)
  | output (channel : Key) (payload : Int)
  | acquire (atSite : Site) (dest generation count : Nat)
  | retire (atSite : Site) (generation : Nat)
  | transfer (atSite : Site) (src dst old fresh : Nat)
  | relocate (atSite : Site) (slot old fresh count : Nat)
  | refused (atSite : Site) (count : Nat)
  | enter (atSite : Site) (callee : Key) (args : List Int)
  | leave (atSite : Site) (callee : Key) (result : Option Int)
  | cleanup (atSite : Site)
  deriving DecidableEq, Repr

structure State where
  memory : World := {}
  events : List Event := []
  deriving DecidableEq

-- Divergence after a finite prefix is either silent or has an infinite
-- sequence of further external outputs. No trailing optional holes, fuel
-- markers or independent, possibly inconsistent prefixes.
inductive Tail where
  | silent
  | productive (channel : Key) (payload : Nat → Int)

def Tail.prefixEvents : Tail → Nat → List Event
  | .silent, _ => []
  | .productive k f, n => (List.range n).map fun j => .output k (f j)

theorem coherent (t : Tail) (n : Nat) :
    ∃ suffix, t.prefixEvents (n+1) = t.prefixEvents n ++ suffix := by
  cases t with
  | silent => exact ⟨[],rfl⟩
  | productive k f =>
    exact ⟨[.output k (f n)], by simp [Tail.prefixEvents,List.range_succ]⟩

inductive Answer where
  | returns (n : Int) | traps | spins | streams (payload : Nat → Int)

structure Input where
  args : List (Key × Value)
  memory : World
  -- One fixed environment for both sides. History includes earlier replies.
  oracle : Key → Int → List Event → Answer

def argument (c : Config) (w : World) (slot : Slot) (arg : Key × Value) : Bool :=
  slot.key == arg.1 && slot.ty == arg.2.ty &&
  match arg.2 with
  | .num n => c.fits n
  | .bit _ => true
  | .slice v =>
    !v.header.owner && w.heap.alive v.header.root &&
    (slot.extent.all (· == v.size)) &&
    match w.cells.lookup v.header.root with
    | none => false
    | some xs => decide (v.base + v.size ≤ xs.length) &&
        c.fits xs.length && xs.all c.fits
  | _ => false

def accepts (c : Config) (h : Interface) (i : Input) :=
  h.params.length == i.args.length &&
    (h.params.zip i.args).all (fun (slot,v) => argument c i.memory slot v)

-- A path-specific read-only projection may share a generation with a
-- writable one. Only a writable view can yield a destination.
inductive Fault where
  | bounds | assertion | panic | external | undefinedAccess | malformed | allocation
  deriving DecidableEq, Repr

inductive Result where
  | normal (v : Value)
  | returned (v : Value)
  | stopped (site : Site) (fault : Fault)
  | diverges (rest : Tail)

structure Observation where
  result : Result
  state : State

abbrev Action := State → Observation
def pureValue (v : Value) : Action := fun s => ⟨.normal v,s⟩
def failAt (p : Site) (f : Fault) : Action := fun s => ⟨.stopped p f,s⟩
def bad := failAt ⟨0,0,0⟩ .malformed

def bind (x : Action) (next : Value → Action) : Action := fun s =>
  match x s with
  | ⟨.normal v,t⟩ => next v t
  | other => other

theorem stopped (x : Action) (s t : State) (r : Result)
    (exit : x s = ⟨r,t⟩) (abrupt : ∀ v, r ≠ .normal v) (k : Value → Action) :
    bind x k s = ⟨r,t⟩ := by
  rw [bind,exit]
  cases r with
  | normal v => exact False.elim (abrupt v rfl)
  | _ => rfl

def argumentValue (i : Input) (k : Key) : Action :=
  match i.args.lookup k with | some v => pureValue v | none => bad

def invoke (c : Config) (i : Input) (p : Site) (k : Key) (arg : Value) : Action :=
  match arg with
  | .num n => fun s =>
    let log := s.events ++ [.call p k n]
    let entry := {s with events := log}
    match i.oracle k n s.events with
    | .returns x =>
      let y := c.wrap x
      ⟨.normal (.num y), {entry with events := log ++ [.reply k y]}⟩
    | .traps => ⟨.stopped p .external,entry⟩
    | .spins => ⟨.diverges .silent,entry⟩
    | .streams f => ⟨.diverges (.productive k f),entry⟩
  | _ => bad

-- Convert only the local access trap to an undefined unchecked operation.
-- A failing operand has already stopped before reaching this continuation.
def access (checked : Bool) (p : Site) (op : ThorSemantics.Action Value) : Action := fun s =>
  let (res,mem) := op s.memory
  let t := {s with memory := mem}
  match res with
  | .ok x => ⟨.normal x,t⟩
  | .error .trap => ⟨.stopped p (if checked then .bounds else .undefinedAccess),t⟩
  | .error .invalid => ⟨.stopped p .undefinedAccess,t⟩
  | _ => ⟨.stopped p .malformed,t⟩

def fetch (v : View) (place : Bool) (j : Nat) : ThorSemantics.Action Value :=
  if place then done (.cell v.header.root j)
  else ThorSemantics.bind (ThorEvaluation.loadCell v j) (fun n => done (.num n))

def store (p : Site) (d x : Value) : Action :=
  match d,x with
  | .cell root j, .num n => fun s =>
    let w := s.memory
    let xs := contents w ⟨root,false⟩
    if w.heap.alive root && j < xs.length then
      let mem := {w with cells := (root,xs.set j n)::w.cells}
      ⟨.normal .unit, ⟨mem,s.events ++ [.write root j n]⟩⟩
    else ⟨.stopped p .undefinedAccess,s⟩
  | _,_ => bad

end ThorTyped
