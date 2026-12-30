import MsFragment
import MsStorageChecks
import CleanupCaseChecks

namespace Practical.Memory.FragmentChecks
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Safety Flow Lifetime History.SourcePlace.Calls.Replay
open Practical.Cleanup Program Practical.Storage
set_option autoImplicit false
open Cases Order
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

def delayed (p : Place) : Cmd := .register (.read p 0 1)
def run (cs : List Cmd) (fuel := 70) :=
  Fragment.scan (fun _ => false) fuel (beginAt empty {} (seq cs))

-- currentSlot
#guard run [one first,one second,delayed first,free first,bind first second] &&
  !run [one first,one second,bind dest first,delayed dest,free first,bind first second] &&
  run [one first,later first,delayed first] &&
  !run [one first,delayed first,later first] &&
  !run [one first,delayed first,free first] &&
  !run [one first,delayed first,free first,.jump .returning,one first]

def survive (bad : Bool) : Cmd :=
  .choose (seq [free first,bind dest second])
    (seq [free second,bind dest (if bad then second else first)])

-- merged
#guard run [one first,one second,survive false,delayed dest] &&
  !run [one first,one second,survive true,delayed dest] &&
  run [one first,one second,bind dest first,.scope (delayed dest),free first] &&
  !run [one first,one second,bind dest first,delayed dest,.scope (later first)] &&
  !run [one first,bind dest first,delayed dest,.action (.relocate first 16)] &&
  !run [one first,delayed first] 1

def breakWith (cs : List Cmd) : Cmd :=
  .loop 1 (seq (cs ++ [.jump (.stop 1)])) .skip

-- loopScope
#guard run [one first,breakWith [later first,delayed first]] &&
  !run [one first,breakWith [delayed first,later first]] &&
  !run [one first,breakWith [later first],touch first] &&
  !run [one first,.loop 1 (seq [delayed first,later first,.jump (.again 1)]) .trap] &&
  run [one first,.loop 1 (seq [later first,delayed first,.jump (.again 1)]) .trap]

end Practical.Memory.FragmentChecks
