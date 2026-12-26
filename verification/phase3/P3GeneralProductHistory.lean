import P3GeneralProductMachine
import P3GeneralDebtFrame

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

open Agreement Agreement.Activation

def flagAt (d : Ports) (vs : List Datum) : Option (Callee × String × Nat × Bool) :=
  match d.results,vs with
  | [r],[.flag b] => if r.type == .base .bool && !r.name.isEmpty then
      some ((r.binder,d.callee.2),r.name,0,b) else none
  | _,_ => none

def projection (p : Program) (d : Ports) (n : Nat) : Stack.Data (project p) where
  paths := paths (project p)
  inputs _ args _ _ :=
    ((frameAt d n args).map Prod.fst).getD [] |>.map fun (c,a) => ⟨c,a,[],[],[]⟩
  outputs _ vs _ := (placed d.outputs vs).getD []
  flag _ := flagAt d

def scope (p : Program) (d : Ports) (x : Stack.SiteOf) :=
  Stack.scope (projection p d x.id.serial) x

structure Visit where
  site : Stack.SiteOf
  unit : UnitDef
  frame : Agreement.Frame

abbrev Point (p : Program) := Replay.Point (project p)
abbrev Config (p : Program) := Replay.Config (project p)
variable {p : Program}

-- A missing layout at either boundary must never become an empty contract.
def measure (p : Program) (zs : List (Point p)) (i : Nat) : Option Visit := do
  let (q,e)::tail := zs.drop i | none
  let x ← Replay.identify (p := project p) q
  let u ← choose p x.declaration
  let (xs,t,ys) ← Replay.splitExit (p := project p) x.outer ((q,e)::tail)
  let vs ← Stack.exiting (α := Datum) x.outer t.2
  let _ ← frameAt u.ports x.id.serial (Stack.args (α := Datum) q.2.current)
  let _ ← placed u.ports.outputs vs
  return ⟨x,u,observe (scope p u.ports x) x.id q t xs ys⟩

def calls (p : Program) (zs : List (Point p)) :=
  (List.range zs.length).filter fun i =>
    (zs[i]?.bind fun z => Replay.identify (p := project p) z.1).isSome

def Visit.checked (z : Visit) : Bool :=
  let s := z.unit.ports.summary
  Replay.Accounting.complete s z.frame &&
    decide (Replay.Accounting.close (receipts s z.frame) z.frame.later = some [])

structure Report where
  receipt : Replay.Receipt
  frames : List Visit

-- Settlement of local names and the contract obligations on the call
-- boundary are separate requirements on one and the same trace.
def review (p : Program) (fuel : Nat) : Option Report := do
  guard (linear (project p) fuel (beginAt p))
  let (zs,a) ← Replay.walk (project p) fuel (beginAt p)
  guard (a.result = .returned [])
  let events := zs.map (Replay.event (project p))
  let [] ← Replay.ledger (beginAt p).1 [] events | none
  let frames ← (calls p zs).mapM (measure p zs)
  guard (frames.all Visit.checked)
  return ⟨⟨events,a⟩,frames⟩

def inspectSource (host : Platform) (req : Production.Origins.Prepared) (fuel : Nat) : Option Report := do
  review (← program host req) fuel

end Production.Standard.General.History.SourcePlace.Calls.Products
