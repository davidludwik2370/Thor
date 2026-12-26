import P3MapCases
import P3PackageCases

namespace Production.Standard.Packages.Parallel
open PartC Flow
open Calls.Mapping (policy machine Mode)
open Packages.Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 85000
set_option maxHeartbeats 70000000

-- Switch to the caller in the middle of a remote range. It can make
-- progress even while the first lane is live. If the caller's queue
-- empties, resume the remote lane, including its last store.
def pause (test : Calls.State → Bool) : Mode → Nat
  | .parent _ => 0
  | .busy _ t => if !t.caller.isEmpty && t.remote.head?.any test then t.remote.length else 0

def between (s : Calls.State) : Bool :=
  match s.frame.scopes with
  | ⟨.scan _ c .read::_,_⟩::_ => c.index == 3
  | _ => false

theorem interleaved : sample order (pause between) 240 500 =
    some (prints ["3","1","2","4","[2, 4, 6, 8]"]) := by decide +kernel

-- Lane two fails to start. Its jobs run on the caller, in order,
-- after lane zero. The other two remote lanes still run independently.
def four := substitute order "workers=2" "workers=4"

theorem mixed : sample four (policy false (5*32)) 240 500 =
    some (prints ["2","4","1","3","[2, 4, 6, 8]"]) := by decide +kernel

-- Hold the first callback's nested allocation live while executing
-- the other callback at precisely the same source locations.
def simultaneous (s : Calls.State) : Bool :=
  match s.frame.scopes with
  | ⟨.scan _ _ (.fork _)::_,_⟩::_ => true
  | _ => false

theorem overlapping : sample nested (pause simultaneous) 240 900 =
    some (prints ["[10, -8]","[]"]) := by decide +kernel

-- Reaching the second allocation while the first is live must be
-- observable. This control rules out accidental sequential replay.
def collide : Mode → Nat
  | .parent _ => 0
  | .busy _ t =>
    if !t.caller.isEmpty && t.remote.head?.any simultaneous then
      -- Select the caller and refuse only the nested output allocation.
      t.remote.length + (t.remote.length+1)
    else 0

theorem overlapRequired :
    (sample nested collide 240 900).map Answer.result =
      some (.trapped ("/p/main.thor",199,228) "pmap: could not allocate the output slice") := by
  decide +kernel

-- Explicitly refute six tempting but incorrect interpretations. A
-- timeout or a stuck evaluation cannot count as a negative control.
theorem counterexamples :
    sample order (policy false 0) 240 500 ≠ some (prints ["3","4","1","2","[6, 8, 2, 4]"]) ∧
    sample four (policy false (5*32)) 240 500 ≠ some (prints ["2","4","1","[2, 4, 0, 8]"]) ∧
    sample order (pause between) 240 500 ≠ some firstCaller ∧
    (sample nested collide 240 900).map Answer.result ≠ some (.returned []) ∧
    bad stale 240 500 ≠ none ∧
    (sample negative (policy false 0 true) 240 300).map Answer.result ≠ some (.returned []) := by
  rw [remotePath,mixed,interleaved,overlapRequired,staleRead,priority]
  decide +kernel

end Production.Standard.Packages.Parallel
