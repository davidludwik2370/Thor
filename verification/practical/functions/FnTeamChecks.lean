import FnTeams
import CallExampleChecks

namespace Practical.CheckedFn.TeamChecks
open PartC Production Production.Standard Production.Standard.General
open Practical.Cleanup Program Cases Practical.Calls Example Teams
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6400000

def jobs (i : Nat) : Pool.Request := ⟨use,key (i+1),issued allocated.1 42⟩
def mainTeam : Team := ⟨both,fun i => some (jobs i),2⟩
def smaller : Team := {mainTeam with count := 1}

-- allOrders
#guard check mainTeam args.heap && check smaller args.heap &&
  check {mainTeam with count := 0} args.heap &&
  !(visit mainTeam 4 (start mainTeam args.heap)) &&
  !(check {mainTeam with count := 3} args.heap) &&
  !(check {mainTeam with jobs := fun i => if i == 1 then none else some (jobs i)} args.heap) &&
  !(check mainTeam expired.heap)

theorem schedulable : check smaller args.heap := by decide +kernel

def targetWith (cmd : Cmd) :=
  {smaller with cat := catalog [{node 1 with code := {cmd}},node 2]}

def clean := (make 1).cmd
def other := (make 9).cmd
-- The two uniform choices agree. A path that first turns right,
-- then left, produces a different allocation. Sampling misses it.
def mixed : Cmd := .choose (.choose clean other) clean
def observed (b : Bool) :=
  Pool.finishAll (targetWith mixed).cat smaller.jobs args.heap
    [.send 0 .remote,.finish 0 (fun _ => b.toNat)]

-- differentReturn
#guard (observed true).isSome && (observed false).isSome &&
  check (targetWith (.choose clean clean)) args.heap &&
  !(check (targetWith mixed) args.heap) &&
  !(check (targetWith (.choose (seq [free first,.trap]) clean)) args.heap)

-- slotsRequired
#guard !(complete mainTeam ⟨[],⟨[],args.heap,[]⟩⟩) &&
  !(complete mainTeam ⟨[],⟨[],args.heap,[(0,[]),(0,[])]⟩⟩) &&
  !(complete mainTeam ⟨[],⟨[],args.heap,[(0,[]),(2,[])]⟩⟩) &&
  !(complete mainTeam ⟨[1],⟨[],args.heap,[(0,[]),(1,[])]⟩⟩)

end Practical.CheckedFn.TeamChecks
