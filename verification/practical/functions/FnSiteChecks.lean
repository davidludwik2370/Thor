import FnPolicyChecks
import FnControl
import FnJoinChecks
import FnWhole

namespace Practical.CheckedFn.SiteChecks
open PartC Production Production.Standard Production.Standard.General
open History Safety Flow Practical.Cleanup Order Program Cases Practical.Calls Example
open Emission PolicyChecks
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 4800000

def quiet : AtSite := {atSource := defaultSite,proc := {bounds := some false}}
def louder := {quiet with stmt := {bounds := some true,types := some false}}

-- localOverride
#guard staticCheck offMode quiet [(header,-1),(header,3)] &&
  !(staticCheck offMode quiet [(header,3),(header,4)]) &&
  !(staticCheck {offMode with compatible := true} quiet [(header,-1)]) &&
  staticCheck offMode louder [(header,-1),(header,4)] &&
  !(staticCheck {offMode with checked := false} louder [(header,3)]) &&
  !(effective offMode true louder).types && !(effective offMode false quiet).types

-- noSyntheticEffects
#guard verify (emit onMode true louder .typeOnly (touch first)) &&
  verify (emit offMode true quiet .assertion (touch first)) &&
  !(verify (emit onMode false quiet .assertion (touch first))) &&
  !(verify (emit offMode false quiet .required (touch first)))

def branch (b : Bool) : Cmd :=
  seq [.action (.mark 1 b),one first,.flag 1 true (later first) (free first)]
-- selectedRegistration
#guard verify (branch true) && verify (branch false) &&
  !(verify (seq [.action (.mark 1 false),one first,.flag 1 true (later first) .skip])) &&
  verify (seq [one first,.choose (later first) (free first)]) &&
  !(verify (seq [one first,.choose (later first) (free first),.register (.release first none)]))

def tmp := Place.temp 0
def seen := Activation.store args.args
def read (s : Program.Store) (c : Cmd) (n width : Nat) :=
  CheckedFn.Control.resolve onMode defaultSite s first 0 n width c (-1)

-- savedPlace
#guard (read seen (.action (.erase first)) 4 2).any
    (Policy.test onMode args.heap seen false 48) &&
  (read seen .skip 5 2).isNone && (read {} .skip 4 2).isNone &&
  (read (put seen tmp ProofChecks.held) .skip 4 2).isNone

-- Obtain each actual publication and follow it back to the caller.
-- Selecting the trap arm above the call produces no such observation.
def receipts (n arm : Nat) := do
  let g := JoinChecks.good
  let t ← Witness.run (plan args.heap false) (fun _ => arm) g.fuel (Splice.start g args)
  let (x,k) ← Ledger.prepare args.heap t.log t.last g.site
  let r ← Graph.find g.cat (key n)
  let p := Activation.review x r.code
  let child ← Witness.run p (fun _ => 0) r.code.fuel (Activation.start x r.code)
  let out ← p.output child.last child.vs
  let tail ← Witness.run (Resume.policy k) (fun _ => 0) k.fuel (Resume.resume k out)
  return ((k.pending.map (fun d : Pure.Debt => d.generation.generation)),(Witness.ended tail).map Ref.generation)

theorem exactReceipts : receipts 1 1 = some ([2],[3,2]) ∧ receipts 2 1 = some ([2],[4,2]) ∧
    receipts 1 0 = none ∧ receipts 2 0 = none := by decide +kernel

theorem allPoints {q} (reached : Whole.Visit JoinChecks.good args q) :
    Whole.safe args.heap q := Whole.checked JoinChecks.accepts reached

end Practical.CheckedFn.SiteChecks
