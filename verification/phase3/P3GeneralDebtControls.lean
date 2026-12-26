import P3GeneralDebtCalls
import P3GeneralLoanControls

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Accounting.Tests
open PartC Control Lifetime Packages.Replay General.Reference.Surface.Tests
open Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
open RequestTests (host)
open General.Reference.ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 210000000
open Agreement

-- Perturb the observations between the initial snapshot and the
-- documented exit. These tests exercise individual clauses only.
def handoffs : Option (List Bool) := do
  let (s,f) ← Loans.Tests.firstFrame ct_moved
  let [x] := f.inputs | none
  let [(c,y)] := f.outputs | none
  let kept := f.body.filter fun r => match r.op with
    | some (.transfer _) => false
    | _ => true
  let stale := {y with epoch := x.path.epoch}
  let noRelease := {f with later := []}
  return [certified s f,complete s noRelease,certified s noRelease,
    complete s {f with body := kept},complete s {f with outputs := [(c,stale)]},
    complete s {f with after := f.before},complete s {f with outputs := []},
    complete s {f with outputs := [(c,y),(c,y)]},
    complete {s with demands := []} {f with inputs := []}]

def consumption : Option (List Bool) := do
  let (s,f) ← Loans.Tests.firstFrame ct_deferred
  let [x] := f.inputs | none
  let [release] := f.body.filter (releaseAt x.path.allocation.base) | none
  let omitted := f.body.filter (fun r => !releaseAt x.path.allocation.base r)
  let old := {x with path := {x.path with epoch := none}}
  return [certified s f,complete s {f with body := release::f.body},
    complete s {f with body := omitted},complete s {f with inputs := [old]},
    complete s {f with after := f.before},complete s {f with before := f.after}]

def flags : Option (List Bool) := do
  let r ← examine ct_two
  let [_,first,second] := r.frames | none
  let s ← first.unit.summary
  let p := first.frame
  let q := second.frame
  let off ← p.flag
  let onA ← q.flag
  let (neg,a) ← Loans.Tests.firstFrame ct_negative
  let inv ← a.flag
  return [validated r,off.activation != onA.activation,off.value != onA.value,
    complete s {p with flag := none},complete s {q with flag := none},
    complete s {p with flag := some {off with value := onA.value}},
    complete s {q with flag := some {onA with value := off.value}},
    complete s {p with flag := some {off with name := "other"}},
    certified neg a,complete neg {a with flag := some {inv with value := !inv.value}}]

def forwarded : Option (List Bool) := do
  let (s,f) ← Loans.Tests.firstFrame ct_owned
  let onwardOnly := f.later.filter (fun x => match x.op with
    | some (.transfer _) => true
    | _ => false)
  let (fresh,other) ← Loans.Tests.firstFrame ct_ret
  let [(_,y)] := other.outputs | none
  let prior := {other.before with next := y.allocation.base.generation + 1}
  return [certified s f,certified s {f with later := onwardOnly},certified s {f with later := []},
    certified fresh other,complete fresh {other with before := prior},
    certified fresh {other with later := []}]

theorem transfers : handoffs = some [true,true,false,false,false,false,false,false,false] ∧
    forwarded = some [true,true,false,true,false,false] := by decide +kernel

theorem cleanup : consumption = some [true,false,false,false,false,false] := by
  decide +kernel

theorem conditions : flags = some [true,true,true,false,false,false,false,false,true,false] := by
  decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Replay.Accounting.Tests
